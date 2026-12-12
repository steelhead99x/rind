# [XS] Confirm CodeRabbit leaves PR descriptions alone

## Goal

The first PR that leaves draft after `.coderabbit.yaml` (setting `reviews.high_level_summary_in_walkthrough: true`) is on `main` shows CodeRabbit's high-level summary in its walkthrough comment, and its description history (`userContentEdits`) has no `coderabbitai` edit, so marking a contributor PR ready no longer voids the security pass `quest review` recorded on it.

## Plan

- CodeRabbit may read the default branch's config, so PRs that left draft before the config merged, including the one adding it, can still be edited.
- Check with `gh api graphql -f query='{repository(owner:"kixel-ai",name:"rind"){pullRequest(number:N){userContentEdits(first:20){nodes{editor{login} editedAt}}}}}'` and the PR's CodeRabbit walkthrough comment.
- If CodeRabbit still edits the description, read its configuration reference again (the `@coderabbitai summary` placeholder, `reviews.high_level_summary_placeholder`, also makes it write the summary into a description containing it; nothing in rind writes it) and fix `.coderabbit.yaml`. Once it passes, delete this quest.

## Waiting

- kixel-ai/rind: a contributor PR leaves draft after the PR adding `.coderabbit.yaml` merges to `main`; check it with `gh pr list -R kixel-ai/rind --state open` and the PR's ready-for-review time.
