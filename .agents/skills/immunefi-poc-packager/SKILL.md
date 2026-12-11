---
name: immunefi-poc-packager
description: >-
  End-to-end Immunefi submission packager for a vulnerability report and Foundry PoC.
  Use whenever the user provides a draft bug bounty report and a Foundry PoC directory and asks
  to polish PoC comments, run an adversarial review with the smartest (Pro) model, upload required
  PoC files to a secret GitHub Gist, generate a standalone from-scratch poc.md with exact file
  placement and git clone instructions, and summarize Immunefi form fields plus forge test
  screenshot commands.
---

# Immunefi Report & Foundry PoC Packager

Prepare a vulnerability report and Foundry PoC for Immunefi submission through a gated pipeline: **known-issue/all-branch gate**, comment cleanup, Pro-model adversarial review, secret GitHub Gist upload, standalone from-scratch `poc.md` generation, and a final submission/screenshot cheatsheet.

## Required Inputs

Before starting, confirm you have both paths (ask if missing):
- **Report path**: e.g., `/path/to/report.md`
- **Foundry PoC directory**: e.g., `/path/to/poc-repo`

---

## Step 0: Known-Issue, All-Branch & Scope Gate (Hard Stop)

Before polishing files or creating a Gist, explicitly confirm the bug is **in scope** and **not** a known issue, intentional design behavior, or already fixed:

1. **Verify Exact Immunefi Program Scope & Out-of-Scope Rules**:
   - Inspect the live Immunefi program's **Assets in Scope** and **Out of Scope & Rules** (`https://immunefi.com/bug-bounty/<program>/scope/` and `information/`, plus any linked scope/known-issues pages). Do **not** rely on a generic search summary alone.
   - Confirm the exact vulnerable **contract, version/tag/commit, and deployment status** match the listed in-scope assets (e.g., if only live mainnet deployments are in scope, verify the vulnerable version is actually deployed on-chain rather than unreleased `main`/dev/vNext code).
   - Check all program-specific **Out of Scope** exclusions (e.g., unreleased contracts, reorg/chain-level assumptions, griefing/DoS exclusions, admin/misconfiguration preconditions, or excluded impact categories).
2. **Check Known Issues (Immunefi, Public Audits & In-Repo Specs/Comments)**:
   - Check the program's **Known Issues** list and **Previous Audits** links, and search the web for `<protocol> immunefi known issues` and `<ContractName> <FunctionName> audit OR vulnerability`.
   - Search the target repository itself (`SECURITY.md`, `KNOWN_ISSUES.md`, `CHANGELOG.md`, `audits/`, `invariants/*.md`, design specs, and inline `// NOTE:` / `// Known` comments around the target code) to confirm the behavior is **not** already documented as a known issue, accepted trade-off, or explicit invariant.
3. **Search GitHub Issues & PRs (both `open` and `closed`)** on the upstream repo for the target contract name, function name, and key parameter names:
   ```bash
   gh api "search/issues?q=repo:<owner>/<repo>+<ContractName>" --jq '.items[] | "\(.number) \(.state) \(.created_at[:10]) \(.title)"'
   gh api "search/issues?q=repo:<owner>/<repo>+<KeySymbol>" --jq '.items[] | "\(.number) \(.state) \(.created_at[:10]) \(.title)"'
   ```
   Inspect any matching PR/issue body and merge status (`base.ref`, `merged_at`) — fixes often land on `dev`/`develop`/`staging` months before merging into `main`.
4. **Check non-default branches (`dev`, `develop`, `staging`)**: Verify the target contract file on active development branches, not only `main`.
5. **Check live production deployment & activity**: Verify whether an active production proxy delegates to the vulnerable implementation (and whether it has real TVL/usage vs. an unlaunched EOA staging deployment).
6. **Hard Stop Gate**: State an explicit verdict (**In Scope & Not Known** vs **Out of Scope / Known Issue / Fixed / Unverified**) with exact evidence (Immunefi rule/asset list, PR/issue/audit URL, in-repo doc/invariant line, branch, and on-chain status). If the issue is out of scope, a known issue, documented as intentional/accepted behavior, already fixed on any branch, or cannot be confirmed as in scope, **STOP immediately** and **do not** create a Gist or proceed with submission packaging unless the user explicitly overrides.

---

## Step 1: Audit & Polish PoC Comments

Read all test files (`test/**/*.t.sol`) and mock/helper contracts (`src/mocks/**/*.sol`) in the Foundry PoC directory, then clean up comments and dead code:

1. **NatSpec headers**: Ensure the main test contract and each test function have clear, concise `@title`, `@notice`, and `@dev` comments explaining the broken invariant, attacker preconditions, and expected balance/state delta.
2. **Inline comments**: Keep comments factual and triager-focused (explain *why* a step matters, units/denominators, and real-protocol equivalents). Remove obvious narration, draft TODOs, internal notes, or duplicate section labels.
3. **Code hygiene**: Remove unused helper functions or dead code, and fix any discrepancy between comments, emitted mock events, and actual assertions.
4. **Verify**: Run `forge test -vv` inside the PoC directory to confirm compilation and 100% passing tests.

---

## Step 2: Adversarial Review via Smartest Plan Bot (`Model: "pro"`)

Delegate a strict, adversarial triage review to a subagent running on **`Model: "pro"`**:

```text
invoke_subagent(
  TypeName: "research",
  Model: "pro",
  Role: "Senior Immunefi Triager",
  Prompt: ...
)
```

Instruct the Pro reviewer to inspect both the report and the Foundry PoC and check for:
1. **Technical validity & hidden blockers**: Access-control modifiers, quote/signature bindings, reentrancy guards, fee/rounding edge cases, or differences between mocks and the real deployed contracts.
2. **On-chain deployment & scope accuracy**: Whether an active proxy delegates to the implementation, exact deployment dates, live contract state/config, verified bytecode hashes, and current upstream GitHub URLs / commit SHAs / line numbers.
3. **PoC rigor**: Whether a control/baseline test exists, whether the PoC measures real token balance deltas (not just logs), and whether any mock oversimplifies a critical check.
4. **Report quality**: Accurate severity/impact wording matching the target Immunefi program's actual Impact dropdown (many programs like Arbitrum use custom Impact strings rather than generic V2.3 defaults), concrete numerical walkthrough, clear mitigation, and removal of internal draft notes.

Apply all valid fixes to both the report and the PoC, then re-run `forge test -vv` (and refresh any `test_run.log`) until everything passes cleanly.

---

## Step 3: Upload Required PoC Files to a Secret GitHub Gist

> **SECURITY RULE**: **NEVER** pass `--public` to `gh gist create`, and **NEVER** push PoC files to a public repository. Always create a **secret** (unlisted) Gist.

1. Check GitHub CLI authentication:
   ```bash
   gh auth status
   ```
   If not authenticated, stop and ask the user to run `gh auth login`.
2. Select **only** the minimal files required to reproduce from scratch (typically `test/*.t.sol`, `src/mocks/*.sol`, `foundry.toml`, and any small fixture files like `impl_code.hex`).
   - **Exclude**: `node_modules/`, `out/`, `cache/`, `.git/`, `lib/`, `.env`, private keys, or RPC API keys.
   - Note: GitHub Gist flattens filenames (no nested folders). If two files share a basename, rename them distinctly and record the mapping.
3. Create the **secret** Gist (omitting `--public` creates a secret gist by default):
   ```bash
   gh gist create -d "PoC verification files" <file1> <file2> ...
   ```
4. Capture the returned secret Gist URL (`https://gist.github.com/<user>/<gist_id>`) and verify it is secret (`gh gist view <gist_id> --raw` or check `public: false` via `gh api gists/<gist_id> --jq .public`).

---

## Step 4: Generate Standalone `poc.md` (From-Zero Reproduction)

Create `<report_basename>_poc.md` alongside the report (e.g., `immunefi_<target>_poc.md`). It must be self-contained and ready to paste into Immunefi's **Proof of Concept** field.

> **NO GIST URL IN `poc.md`**: Do **NOT** include the actual secret GitHub Gist URL anywhere inside `poc.md`. Keep the Gist URL out of `poc.md` and present it only in Step 5 alongside the Immunefi form-filling fields.

1. **Target & On-Chain Deployment Table**: Upstream repo URL + commit SHA, live proxy & implementation addresses, runtime bytecode hash (if applicable), and verified external dependency addresses.
2. **PoC File Placement Table**: List every required PoC file (from the attached/submitted PoC files) with its **exact target path** inside the reproduction directory (without embedding the Gist URL).
3. **From-Zero (`0 -> 100%`) Reproduction Steps**: Provide a single copy-pasteable shell sequence that works on a clean machine:
   - Prerequisites (`git`, `forge`, `cast`, `node`/`npm` if needed).
   - `git clone` of the upstream target repository at the exact commit (or `forge init` if standalone).
   - Explicit `mkdir -p` and file-placement instructions (e.g., copying the attached PoC files or cloning `<POC_GIST_URL>` into `_poc_files` and copying each file to its exact destination path, without hardcoding the secret Gist URL).
   - Dependency installation (`forge install` / `npm install`).
   - Execution commands (`forge test -vv` and `forge test --mt <headline_test> -vvvv`).
4. **Test Case Summary Table**: Each test function name and the exact security property / impact it proves.
5. **Observed `forge test -vv` Output**: Paste the exact verbatim passing test output from Step 2.
6. **Scope & Modeling Notes**: Explicitly state what runs as real bytecode/fork vs. what is stubbed and why.

---

## Step 5: Final Immunefi Submission & Screenshot Guide

Finish by presenting a concise, ready-to-use summary for the user:

1. **Immunefi Form-Filling Table**: Exact copy-paste values for:
   - `Title`
   - `Asset` (which repo/contract to pick in the dropdown)
   - `Severity`
   - `Impact` (exact Impact dropdown string from the target Immunefi program — use custom program strings when applicable, not generic V2.3 defaults; see Reference below)
   - `Description / Vulnerability Details` (which report file/sections to paste)
   - `Proof of Concept` (paste `poc.md` + secret Gist URL)
2. **Secret Gist URL** (confirmed `public: false`).
3. **Clean `forge test` Screenshot Commands**: Give exact commands the user can run in their terminal to capture a crisp screenshot for the submission:
   ```bash
   # Full suite overview (all passing tests + headline balance logs)
   cd <poc_dir> && clear && forge test -vv --color always

   # Focused headline exploit test (compact screenshot)
   cd <poc_dir> && clear && forge test --mt <headline_test_name> -vv --color always
   ```
   Include a brief tip on what to keep visible in the screenshot: the command line, `[PASS]` status, key `Logs:` showing attacker/victim balance deltas, and the `Suite result: ok.` summary line.

---

## Program-Specific Impact Dropdown References

### Arbitrum (`immunefi.com/bug-bounty/arbitrum`)

Use the exact verbatim Impact string from Arbitrum's Immunefi dropdown:
- `Direct theft of user funds that is NOT mitigiated by a protocol-enforced delay`
- `Direct theft or permanent freezing of user funds that IS mitigated by a protocol-enforced delay`
- `Permanent freezing of funds (cannot be fixed by upgrade)`
- `Permanent freezing of funds (can be fixed by upgrade)`
- `Insolvency`
- `Incorrectly confirmed assertion / incorrectly resolved BoLD challenge, NOT detected by honest validators, that allows proving an invalid withdrawal`
- `Incorrectly resolved BoLD challenge that is detected by honest validators, or that does not allow proving an invalid withdrawal`
- `Denial of Service (DoS) Attacks that cause network-wide outages (attacks that only take down the RPC do not count)`
- `Damage relating to withdrawing funds via fast bridges`
- `Bugs relating to reorgs`
- `Block stuffing for profit`
- `Smart contract unable to operate due to lack of funds`
- `Smart contract fails to deliver promised returns, but doesn’t lose value`
- `Griefing (e.g. no profit motive for an attacker, but damage to the users or the protocol)`
- `Theft of gas`
- `Unbounded gas consumption`
