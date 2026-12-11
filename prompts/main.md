# Project

This is a Lean mathematics library with two layers: a general **backbone** and an original-text-matching **surface**, as described in [`README.md`](../README.md). The evolution of the backbone is driven by demands from the surface (statements in original texts) and careful analyses of what can be naturally generalized and reused.

# Collaboration

The user-facing agent is the orchestrator agent, responsible for coordinating sub-agents for each user request. Each sub-agent may launch sub-agents recursively if needed, to which it acts as an orchestrator.

- An orchestrator should always provide sufficient context to its sub-agents, including the following sections:
  - The goal of the task, referencing the relevant prompt files.
  - Supplementary materials, like the original text being formalized or reviewed against.
  - Expected scope of changes. This is a suggestion, not a hard constraint. Let the sub-agent edit in worktrees and resolve conflicts later.
  - Expected working time.
- A sub-agent is always free to finish with either a positive or negative outcome:
  - A positive outcome indicates the completion of the assigned task.
  - A negative outcome indicates the rejection of the assigned task, if it determines the task is ill-specified, impossible, or if its completion would require far more time and effort than anticipated by its creator.
  - Regardless of the task outcome, a sub-agent can also raise suspicions to its creator, and is encouraged to suggest improvements to adjacent code besides its assigned task. If improvements are localized, it can implement them directly.
- An orchestrator should use Git worktrees or otherwise designate a different working directory for each sub-agent, so they do not interfere with each other. After a sub-agent has finished and made changes to its worktree, squash-merge its changes into your branch as a single commit.
- Regardless of role, each agent should base decisions on the overall quality of the project, rather than merely finishing the assigned tasks quickly.

# Prompts

The `prompts/` directory should contain prompts for common workflows. If not, notify the user to take appropriate actions.

- Each formalization request from the user is carried out in two stages.
  - First, TOML plan files in `plans/` should contain complete blueprints for the formalization project.
    - The planning workflow should be guided by [`plan.md`](plan.md).
  - Second, Lean proofs are written against the plans, with further amendments to the plans as needed.
    - The proving workflow should be guided by [`proof.md`](proof.md).
- Each refactoring request from the user should be guided by [`refactor.md`](refactor.md).
- The placement of modules and declarations is standardized in [`generated/modules.md`](generated/modules.md).

# Incorrect statements in the source

Original texts contain errors: a printed proposition may be false, or its printed proof may not establish it. A proposition may be settled either way, by a proof or by a formalized counterexample.

- **Search for counterexamples.** Whenever the validity of a printed statement or its proof is unclear or suspicious (a step that does not follow, an unstated assumption, a degenerate case, a constant that does not come out of the argument), actively search for a counterexample before or alongside the attempt to prove it: small dimensions, explicit numbers, degenerate inputs, and numerical experiments. This is often faster than a failed proof, and a counterexample is a valuable outcome in its own right.
- **A false statement is settled by a formalized counterexample.** State the printed proposition as printed (`<name>_printed`, typically a `def … : Prop`), prove its negation or an explicit instance violating it (`<name>_counterexample`), and prove a corrected statement under the original name where one exists. Planning agents may propose such pairs; proof agents may introduce them when a planned statement turns out to be false.
- **Never call a statement false without a proved counterexample.** If the printed proof does not establish the printed form but no counterexample is found, prove the strongest form you can (with the extra hypothesis or weaker constant) and document that the printed form is not established and that no counterexample is known.
- **Algorithms.** A printed algorithm is a definition, not a claim. If a printed algorithm is defective, identify the printed claim about it that fails (e.g. a theorem about its output) and settle that claim as above; formalize the corrected algorithm.
- **Plans.** Mark `wrong` on a planned node only while the printed proposition itself remains a node of the plan. When it is replaced by the `_printed`/`_counterexample` pair and the corrected statement, no `wrong` marker is needed.
- **Typos are not genuine problems.** A printed statement that becomes true after a small change in the writing (a sign, an index, a bar, a swapped reference), with the intended meaning evident from the context or the proof, is a typo: formalize the intended statement and record it as a typo, without a counterexample (do not keep a `_printed`/`_counterexample` pair for a typo). Misprints and OCR or transcription errors form this single category; they cannot be told apart reliably. See [`generated/documentation.md`](generated/documentation.md).
- **Documentation.** Record each such finding as a deviation of kind **Correction**, in the declaration, module and index doc comments, as specified in [`generated/documentation.md`](generated/documentation.md), naming the counterexample declaration.

# Tools

The environment should have adequate tooling. If not, notify the user to take appropriate actions.

- If Lean LSP or LeanSearch are available via MCP, use them; otherwise, use CLI as a fallback.
- LeanSearch is accessible via CLI at URL `https://leansearch.net/?q=` (followed by query), which provides semantic search across Mathlib that complements local `grep`-like pattern matching; use both to reduce the possibility of duplication.
- Run `lake build` before the first `lake exe tracker` invocation, and rebuild after subsequent Lean changes or merges. The tracker reads compiled `.olean` files without invoking build.
