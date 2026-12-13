# Which recurring requirements need a joint controller decision

**A controller can meet every physical requirement and still have to change its behavior to prove it.** In one family the physical events stay identical, occurrence by occurrence. An authorized pool of two individually uninformative reports makes proof free. Keeping them separate costs order √n extra disclosures in the busiest n ticks if the decision maker sees the event before paying, but order n if it learns only afterward. All three comparisons demand an exponential bound on waiting for evidence from the initial law.

For the elaborator, the useful distinction is between **which clauses need a joint proof, which need a common decision, and which earlier choices must reopen to preserve all completions**. These give different groupings even on finite worlds. The five studies below are in reading order, not a compulsory sequence of refinements.

# 1 Which events can a reader certify

Start with the interpreted events. Two marks required together are one joint event. A report from any authorized reader is different from a report by each. For each reader keep the states possible after its own word of observations. Also track those still possible without a mark since that reader’s last report. Report when this second set empties. Only this debt restarts. For an immediate safety alarm, test the name and date of the first violation on matching prefixes. Truth ranges over physical alternatives, not just the eventual controller’s choices.

Ask whether the clauses in a group force those reports at the requested strength. For implication on every physical path look for a reachable tour meeting the premises while avoiding the report. For almost-sure progress under fully informed choices, the obstruction is a reachable end component inside the viable region, avoiding the report, bearing all required marks and closed under every positive outcome of the selected moves. For stationary finite observers, instead track hidden alternatives that stay silent while the controller still meets its duties. Proof groups are closed under unions but can lack a finest partition: one clause can be provable with either of two others, yet not alone. [Clause study](../recurrence-and-disclosure/which-recurring-requirements-need-a-joint-proof.tex), Theorems 1, 5–7 and Lemma 4; [review](../recurrence-and-disclosure/independent-review-of-which-recurring-requirements-need-a-joint-proof.tex), §§2–4.

# 2 What can survive a handoff

Given local rules over a fixed interval, connect possible block records if any one reader cannot distinguish them. Every label the readers compute separately in common must be constant on each connected component. Pooling their observations can reveal more, but even the pool can miss the actual marks.

**For one controller**, safe local rules need positive routes to each recurrent event from each possible hidden start, not access to that start. Uniform exponential bounds across compact continuous families also test limiting entrants per state. Sure progress needs descent on every outstanding branch. Agreement on viable moves can suffice despite different beliefs. A common-record solution suffices; failure even with pooling rules out success. A gap leaves unrestricted private recall undecided.

**For a particular proof stream**, equal personal words at the same label must give equal outputs, and each component must admit one next label. A minimum cover of verifier states (including hidden fixed law class where relevant, with no free clock) closed under those tests gives the minimum number of labels. [Handoff study](../recurrence-and-disclosure/when-can-the-readers-forget-their-past.tex), Theorems 2–4; [review](../recurrence-and-disclosure/independent-review-of-repeated-progress-without-a-physical-reset.tex), §1 corrects Proposition 9 on hidden marks. For literal proof outputs see clause study, Proposition 9 and its review §4.

# 3 What changes when the standing observations fail

Keep the physical duty. Add the report as a separate event and compare standing choices with authorized changes. A sufficient protection test preserves the joint law of the next protected state and events at each hidden state. Preserving this law alone need not preserve the same samples.

In the opening comparison a paid disclosure can also open permanent access, but every finite series can fail. With advance information, one payment after waiting for a mark secures fresh evidence. Without it, each payment can reveal zero and fail to open access. Require the same exponential promise **after every positive physical prefix** and even advance information costs linear order. Neither promise is a sure deadline. [Hard budget study](../recurrence-and-disclosure/how-often-must-a-controller-change-what-can-be-proved.tex), Theorems 2, 3 and 7, §7; [review](../recurrence-and-disclosure/independent-review-of-hard-budgets-for-recurring-evidence.tex), §§1–2.

# 4 Which duties require the same choices

Here and in §5, fix finite dynamics and one lawful decision record of realized prescriptions and observations. Proof readers can remain separate. B(n) is the largest number of changes in any supported n-tick window. For a root waiting grade β, measure every window starting at a deterministic date t under the law generated from the original start:

```math
\begin{gathered}
B(n)=O(1+n^a),\quad 0<a<1,\\
\sup_t\Pr(\text{no event on }(t,t+n])\le C e^{-c n^\beta},\quad 0<\beta\le1 .
\end{gathered}
```

**Joint.** Choose one safe region of possible-state sets with positive routes to all duties from every possible hidden start, including almost-sure-only duties. Every possible start needs a route to a common part sustaining all positive waiting grades without charges, if any are required. Keep one bounded account with at least one move per support reducing it by at least its charge on every branch. Grades above θ = min(1, a/(1−a)) and conditional exponential duties need routes under that account. It does not cap spending over the entire execution.

**Separate.** For a < β ≤ θ, test each duty using layers of bounded charges: from every support, can the decision maker establish one fresh occurrence almost surely? After the joint tests pass, these individual witnesses suffice. This exact criterion assumes uniform lower bounds away from zero on positive probabilities of augmented hidden states given the decision word and, for intermediate duties, on nonzero miss probabilities given the ending decision word. Constants are not prescribed.

**Earlier choices.** Compute the greatest region passing these tests. A fully prescribed safe, legal finite decision tree extends exactly when every possible leaf lands inside. Compare a grade list with every lowering of one duty by one level (conditional or above θ, intermediate, positive up to a, almost sure, absent). If some path leaves full viability while every possible outcome of each selected move stays viable for every lowering, the active duties must stay together. Connecting all such groups gives the finest partition preserving extendibility of every such tree, not its particular tail. [Mixed duties study](../recurrence-and-disclosure/which-recurring-proofs-can-share-a-controller.tex), Theorems 1, 3–5; [review](../recurrence-and-disclosure/independent-review-of-shared-recurring-proofs-and-open-controller-choices.tex), §§1–2.

# 5 Which retained entries must reopen

For one solution, a tied entry uses one distribution, drawn afresh on every call. Test it as a forced draw, charging the realized act. An open ancestor must admit one choice compatible with all required continuations. The same table must work across branches.

For **every** successful controller, start from an attainable problem with a fixed finite address map, keep the duties fixed, allow unrestricted independent row probabilities and choose a table per controller. A row can stay tied exactly when at most one viable decision word calls it, or every such word forces the same single act. Otherwise even two different branches can need different probabilities. Releasing all violations preserves every reached conditional decision. For mere existence, some families need only one release somewhere in each required set. [Retained table study](../recurrence-and-disclosure/which-recurring-decisions-can-use-one-retained-table.tex), Theorems 1–2, 6 and 9; [review](../recurrence-and-disclosure/independent-review-of-retained-decisions-and-the-cost-of-remembering-paid-cycles.tex), §§1–4.

# What remains open

**When can quiet waiting substitute for paid clarification?** If readiness develops unseen, the chance of still being unready can shrink while its possibility never disappears. The hard budget study §7 obtains logarithmic cost for exponential evidence in this case. The support alone loses that probability. A broader test would have to derive its effect from the input laws without assuming the posterior lower bound. That question concerns one decision record. With separate private decision memories the handoff study’s Theorem 8 rules out a general decision test for finite-memory existence.

**Review boundary.** The budget review’s mixed-rate extension was rederived in the reviewed mixed study. Reviewer-only additions include the stationary semialgebraic rate gap (clause review §5), the scattered-commitment partition and fixed allowances (mixed review §§3–4), and calibration and paid-cycle memory growth (table review §§5–6).
