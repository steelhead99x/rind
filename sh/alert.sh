#!/usr/bin/env bash
# Workflow failure alerts to T3 with Discord fallback.
# Usage:
#   sh/alert.sh discord    Post the current workflow_run failure, one alert per
#                          failed suite of a nightly or weekly run.
#   sh/alert.sh timed-out [JOB...]
#                          Print yes when a cancelled job of the run, or one of
#                          the job IDs given, hit its time limit, no when none
#                          did.
#   sh/alert.sh check      Check job time limits and alert.yml coverage.
#
# Environment (discord):
#   ALERT_TOKEN       Optional bearer token for T3 delivery.
#   ALERT_T3_URL      Optional HTTPS receiver override.
#   DISCORD_WEBHOOK   Required for fallback to the #alerts channel.
#   RUN_REPO          Repository, since the channel is shared.
#   RUN_NAME          Workflow name (github.event.workflow_run.name).
#   RUN_URL           Run html_url.
#   RUN_CONCLUSION    failure, timed_out, startup_failure, or cancelled.
#   RUN_EVENT         What triggered the failed run (schedule, push, ...).
#   RUN_REF           head_branch.
#   RUN_TITLE         display_title, usually the commit subject.
#   RUN_ACTOR         Triggering actor login.
#   RUN_ID            Run id, to classify a cancellation and find the suites.
#   RUN_ATTEMPT       Run attempt, for the same.
#   GH_TOKEN          Token with actions: read and checks: read, for the same.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
workflows=.github/workflows

discord() {
    case ${RUN_NAME:-} in
        nightly | weekly) suites ;;
        *) alert "${RUN_NAME:-workflow}" "${RUN_CONCLUSION:-failed}" "${RUN_URL:-}" 120 ;;
    esac
}

# nightly.yml and weekly.yml call a workflow per suite, whose jobs GitHub names
# `<suite> / <job>`. Each suite that failed gets its own alert, which links the
# job that failed first.
suites() {
    local failed suite conclusion url ids posted=0 status=0
    # A deadline leaves the 5-minute job time to post.
    if ! failed=$(timeout 60 gh api --paginate \
        "repos/$RUN_REPO/actions/runs/$RUN_ID/attempts/$RUN_ATTEMPT/jobs?per_page=100" \
        --jq '.jobs[] | {id, conclusion, html_url, completed_at, suite: (.name | split(" / ")[0])}' | jq -rs '
            map(select(IN(.conclusion; "failure", "timed_out", "cancelled"))) | group_by(.suite)[]
            | map(select(.conclusion != "cancelled")) as $failed
            | (if $failed == [] then . else $failed end | sort_by(.completed_at)) as $jobs
            | [$jobs[0].suite, $jobs[0].conclusion, $jobs[0].html_url, ($jobs | map(.id) | join(" "))] | @tsv'); then
        alert "$RUN_NAME (could not list its suites)" "${RUN_CONCLUSION:-failed}" "${RUN_URL:-}" 60
        return
    fi
    # One suite's failed delivery must not drop the next one's.
    while IFS=$'\t' read -r suite conclusion url ids; do
        [[ -n $suite ]] || continue
        posted=1
        # shellcheck disable=SC2086 # Job IDs, one argument each.
        (alert "$RUN_NAME / $suite" "$conclusion" "$url" 15 $ids) || status=1
    done <<<"$failed"
    # A run that failed before any job started, such as one whose caller grants
    # a suite too little, names no suite.
    if ((posted == 0)) && [[ ${RUN_CONCLUSION:-} != cancelled ]]; then
        alert "$RUN_NAME" "${RUN_CONCLUSION:-failed}" "${RUN_URL:-}" 60
    fi
    return "$status"
}

# Post one alert: alert WORKFLOW CONCLUSION URL SECONDS [JOB...]. SECONDS bounds
# telling whether the cancelled JOBs, or the run's, hit their time limit. jq
# builds the body so a commit subject with quotes or newlines can't produce
# malformed JSON.
alert() {
    local workflow=$1 conclusion=$2 link=$3 seconds=$4 verdict
    shift 4
    local title="${RUN_REPO:-rind} $workflow $conclusion"
    # A job past its time limit ends cancelled, not timed_out, and so does a
    # run that a hand cancel, a newer run in its concurrency group, a pending
    # Release behind another, or a nightly batch with nothing to do stops. Only
    # the first is an alert. A cancellation that can't be classified still
    # posts: nothing watches Alert, so dropping it would hide the hang it may
    # be.
    if [[ $conclusion == cancelled ]]; then
        if ! verdict=$(timeout "$seconds" sh/alert.sh timed-out "$@"); then
            title+=", could not tell whether it hit a time limit"
        elif [[ $verdict == no ]]; then
            echo "not posting: no cancelled job of $workflow hit its time limit"
            return 0
        else
            title+=" at its time limit"
        fi
    fi

    local t3_url="${ALERT_T3_URL:-https://kixel.quest/alerts}"
    if [[ -n "${ALERT_TOKEN:-}" ]]; then
        local t3_payload response body status reason
        t3_payload=$(jq -cn \
            --arg repo "${RUN_REPO:-kixel-ai/rind}" \
            --arg workflow "$workflow" \
            --arg conclusion "$conclusion" \
            --arg title "$title" \
            --arg url "$link" \
            --arg body "${RUN_TITLE:-}" \
            --arg ref "${RUN_REF:-unknown}" \
            --arg event "${RUN_EVENT:-unknown}" \
            --arg actor "${RUN_ACTOR:-unknown}" \
            '{
                source: "ci",
                repo: $repo,
                workflow: $workflow,
                conclusion: $conclusion,
                ref: $ref,
                event: $event,
                actor: $actor,
                url: $url,
                title: $title,
                body: $body
            }')
        # The receiver returns 201 for a new thread and 200 for an existing one,
        # with JSON containing string `action` and non-empty string `threadId`.
        # Never follow redirects (--max-redirs 0); curl exits 0 on 3xx without -L.
        if [[ $t3_url != https://* ]]; then
            reason="non-HTTPS ALERT_T3_URL"
        elif response=$(curl -s --proto '=https' --max-redirs 0 --globoff -w '\n%{http_code}' \
                --connect-timeout 5 --max-time 30 \
                -H "Content-Type: application/json" -H @- \
                -d "$t3_payload" "$t3_url" <<<"Authorization: Bearer $ALERT_TOKEN" 2>/dev/null); then
            if [[ $response == *$'\n'* ]]; then
                status=${response##*$'\n'}
                body=${response%$'\n'*}
            else
                status=''
                body=''
            fi
            if [[ $status == 200 || $status == 201 ]]; then
                if jq -se 'length == 1 and (.[0] | type == "object" and (.action | type == "string") and (.threadId | type == "string" and length > 0))' >/dev/null 2>&1 <<<"$body"; then
                    return 0
                fi
                reason="HTTP $status invalid ack"
            elif [[ $status =~ ^[0-9]{3}$ ]]; then
                reason="HTTP $status"
            else
                reason="invalid HTTP status"
            fi
        else
            reason="curl exit $?"
        fi
        if [[ ${GITHUB_ACTIONS:-} == true ]]; then
            echo "::warning::t3-alerts delivery failed ($reason); falling back to Discord"
        else
            echo "warning: t3-alerts delivery failed ($reason); falling back to Discord" >&2
        fi
    fi

    : "${DISCORD_WEBHOOK:?DISCORD_WEBHOOK is required}"

    local payload
    payload=$(jq -n \
        --arg title "$title" \
        --arg url "$link" \
        --arg desc "${RUN_TITLE:-}" \
        --arg ref "${RUN_REF:-unknown}" \
        --arg event "${RUN_EVENT:-unknown}" \
        --arg actor "${RUN_ACTOR:-unknown}" \
        '{
            embeds: [{
                title: $title,
                url: $url,
                description: $desc,
                color: 15548997,
                fields: [
                    { name: "Ref", value: $ref, inline: true },
                    { name: "Trigger", value: $event, inline: true },
                    { name: "Actor", value: $actor, inline: true }
                ]
            }]
        }')

    # A rejected webhook fails the run instead of dropping every future alert,
    # and a stalled endpoint fails in seconds instead of at the job timeout.
    curl -sS --fail-with-body -X POST \
        --connect-timeout 5 --max-time 15 \
        -H "Content-Type: application/json" \
        -d "$payload" \
        "$DISCORD_WEBHOOK"
}

# Both forms GitHub writes: "The job has exceeded the maximum execution time
# of 1h0m0s" for timeout-minutes, and "The job running on runner ... has
# exceeded the maximum execution time of 360 minutes." for the hosted limit.
timed_out() {
    : "${RUN_REPO:?}" "${RUN_ID:?}" "${RUN_ATTEMPT:?}" "${GH_TOKEN:?}"
    local jobs=$* id hits
    # Assignments, not pipes or conditions, so errexit fails on a bad request.
    [[ -n $jobs ]] || jobs=$(gh api --paginate "repos/$RUN_REPO/actions/runs/$RUN_ID/attempts/$RUN_ATTEMPT/jobs?per_page=100" \
        --jq '.jobs[] | select(.conclusion == "cancelled") | .id')
    for id in $jobs; do
        hits=$(gh api --paginate "repos/$RUN_REPO/check-runs/$id/annotations?per_page=100" \
            --jq '.[].message | select(test("has exceeded the maximum execution time of "))')
        if [[ -n $hits ]]; then
            echo yes
            return 0
        fi
    done
    echo no
}

# A workflow's name when a failure there would otherwise go unseen: it runs
# outside a pull request (whose failure shows on the PR), outside a queue
# candidate (whose failure goes to the queue watcher and fixer), outside a
# caller (whose run reports it), and outside a manual dispatch (whose
# dispatcher is watching it). A workflow without a name can't be listed in
# alert.yml, so it is an error rather than a skip.
# shellcheck disable=SC2016 # A jq program, not a shell expansion.
alertable='
    (.on | if type == "string" then [.]
        elif type == "array" then .
        elif type == "object" then keys
        else error("cannot read on:") end) as $triggers
    | ((.on | type == "object")
        and (.on.push | type == "object")
        and ((.on.push | keys) - ["branches", "paths", "paths-ignore"] == [])
        and (.on.push.branches | type == "array" and length > 0 and all(type == "string" and startswith("quest-queue/")))) as $queue_push
    | ($triggers - (["pull_request", "pull_request_target", "merge_group", "workflow_call", "workflow_dispatch"]
        + (if $queue_push then ["push"] else [] end))) as $alert_triggers
    | if $alert_triggers == [] then empty
    elif (.name | type) != "string" or .name == "" then error("no top-level name:")
    else .name end'

check() {
    local file name expected=() watched missing
    shopt -s nullglob
    for file in "$workflows"/*.yml "$workflows"/*.yaml; do
        # Reusable workflow calls take their limits from the called jobs.
        # azure-bench-workflow sizes bench on migration.
        case ${file##*/} in
            bench.yml) ;;
            *)
                missing=$(yq '.jobs | to_entries | .[] | select(.value.uses == null and .value.timeout-minutes == null) | .key' "$file")
                if [[ -n "$missing" ]]; then
                    echo "$file: missing job timeout-minutes: $missing" >&2
                    return 1
                fi
                ;;
        esac
        # Watching itself would be a trigger loop.
        [[ ! "$file" =~ /alert\.ya?ml$ ]] || continue
        if ! name=$(yq -o=json . "$file" | jq -r "$alertable"); then
            echo "sh/alert.sh: cannot classify $file" >&2
            return 2
        fi
        [[ -z "$name" ]] || expected+=("$name")
    done
    watched=$(yq '.on.workflow_run.workflows[]' "$workflows/alert.yml")

    if diff -u --label expected --label alert.yml \
        <(printf '%s\n' "${expected[@]}" | sort -u) <(sort -u <<<"$watched") >&2; then
        echo "alert.yml watches all ${#expected[@]} alertable workflows"
    else
        echo "alert.yml's workflow list is out of sync with $workflows/" >&2
        return 1
    fi
}

case "${1:-}" in
    discord) discord ;;
    timed-out) timed_out "${@:2}" ;;
    check) check ;;
    *)
        echo "usage: sh/alert.sh discord|timed-out|check" >&2
        exit 2
        ;;
esac
