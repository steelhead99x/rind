# [XS] CodeRabbit leaves PR descriptions alone

## Goal

CodeRabbit writes its high-level summary into its walkthrough comment instead of appending it to the PR description, so marking a contributor PR ready no longer edits its body and voids the security pass that `quest review` recorded on it.

## Plan

Decided 2026-12-11 (maintainer, `/quest-run`): add a repository `.coderabbit.yaml` setting `reviews.high_level_summary_in_walkthrough: true`, which CodeRabbit's [configuration reference](https://docs.coderabbit.ai/reference/configuration) documents as placing the summary "in the walkthrough instead of the description". Keep its other settings at their defaults.

- Found on [kixel-ai/rind#1737](https://github.com/kixel-ai/rind/pull/1737) and [kixel-ai/rind#1735](https://github.com/kixel-ai/rind/pull/1735): each left draft with a clear security pass, CodeRabbit appended its summary to the description, `quest status` turned to `security-pass stale-body`, and each needed another review round to restore the body.
- The `@coderabbitai summary` placeholder (`reviews.high_level_summary_placeholder`) still makes CodeRabbit write the summary into a description that contains it. Nothing in rind writes it, so leave it alone.
- Check the setting on the first PR that leaves draft after the `.coderabbit.yaml` change merges to `main` (CodeRabbit may read the default branch's config, so earlier PRs, including the one adding it, can still be edited): CodeRabbit's walkthrough comment holds the summary, and the PR's description history (`userContentEdits`) shows no `coderabbitai` edit.
