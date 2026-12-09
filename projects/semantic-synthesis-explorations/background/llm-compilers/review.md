---
title: "Large language models in compiler frameworks"
subtitle: "A critical scoping review and evidence map"
date: "Literature searched through 9 December 2026"
lang: en-US
documentclass: article
fontsize: 11pt
geometry: margin=0.85in
mainfont: DejaVu Serif
sansfont: DejaVu Sans
monofont: DejaVu Sans Mono
colorlinks: true
linkcolor: NavyBlue
urlcolor: NavyBlue
toc: true
toc-depth: 2
numbersections: true
header-includes:
  - \usepackage{microtype}
  - \usepackage{fvextra}
  - \setcounter{secnumdepth}{2}
  - \usepackage{tocloft}
  - \setlength{\cftsecnumwidth}{2em}
  - \setlength{\cftsubsecnumwidth}{3em}
  - \DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,commandchars=\\\{\}}
---

# Audit, scope and principal finding

Language models enter compiler frameworks through several materially different interfaces: they choose among existing transformations, propose a new transformed program, generate compiler implementation code, construct tests, or supply representations and diagnostics used by another component. The strongest architectural distinction concerns **what is allowed to change and which component accepts it**. Choosing a legal pass sequence leaves transformation implementation with the compiler. Emitting new LLVM IR, CUDA or target assembly creates a fresh semantic-preservation obligation. Writing a compiler pass creates an obligation over a family of future inputs. Generating a test can expose a violation without certifying any implementation. These interventions cannot share one undifferentiated success rate.

This review assembles **197 indexed records**: 132 Direct, 28 Enabling, 16 Adjacent and 21 Context. These are counts of bibliographic records, not independent replications, product deployments or proven transformations. The evidence map records the model's role, produced artifact, downstream consumer, correctness oracle, evaluation population, reported result, limitations and source-reading depth. Full-text or full primary-material examination was used for 64 records, including four software, documentation or engineering-report records; 132 records were inspected at primary-abstract depth, and one is explicitly metadata-only. The metadata-only record is a bibliographic lead, not an evidentiary basis for an efficacy claim. Numerical claims retain their source, comparison and denominator. No experimental replication or fresh compiler verification is claimed.

The literature supports a qualified conclusion: pretrained models can supply useful search proposals, code transformations, test generators and proof scripts, especially when conventional tools return detailed feedback. The evidence does **not** establish a generally reliable replacement for an optimizing compiler. Later evaluations show why: performance maxima can coexist with a worse median; a compilation success can hide a wrong result; a correct result on sampled tensors can coexist with invalid memory access; a kernel benchmark can omit most of a real workload; and a verifier extension can have an unproved soundness obligation. The review follows those boundaries rather than equating an accepted candidate with a universal compiler claim.

## What counts as compiler integration

A **Direct** record studies an LLM in a pipeline that selects, constructs, optimizes, translates, implements, verifies or tests compiler-relevant artifacts. The pipeline must have an identifiable input representation and downstream tool or execution semantics. A source-conditioned translation from PyTorch to CUDA qualifies as a lowering candidate even when the system operates outside a production compiler. That differs from claiming it has been integrated as a compiler pass. The distinction is retained in the artifact and consumer fields.

**Enabling** records study compiler representations, datasets, evaluations, build restoration, diagnostics or other components without themselves establishing the corresponding compiler transformation or implementation result. A study whose primary contribution is a benchmark or dataset is classified as Enabling, even if it evaluates direct compiler operations or includes a baseline agent. Method papers proposing compiler testing, validation or transformation remain Direct. Mixed studies are assigned one primary contribution for counting; their actual roles remain in the evidence fields. **Adjacent** records retain informative boundary cases: task-trained neural compilers without broad language pretraining, general performance-oriented code generation, reverse engineering, and compiler-inspired agent orchestration. **Context** records supply classical methods, verification principles, experimental infrastructure and discovery surveys.

The LLM strand includes general language/code foundation models and large autoregressive models trained specifically across compiler corpora. The early Cummins model, trained from scratch on compiler data, is therefore retained alongside later models adapted from Code Llama. Task-trained neural predecessors without general-code pretraining remain explicitly identified comparators. Smaller pretrained code models are retained when their demonstrated compiler role meets the inclusion rule. This is a review convention, not a claim that a universally accepted size or pretraining threshold separates the fields; model origin and function remain visible in the evidence records. The record is a study, so a substantive follow-up can be distinct while preprint and proceedings versions of the same study are consolidated. Names are not reliable identifiers: Meta's *LLM Compiler* concerns compiler optimization, whereas Kim et al.'s *LLMCompiler* plans parallel external tool calls [C022](#c022).

The declared boundary excludes an exhaustive review of general code generation, automated repair, theorem proving, binary analysis and compilers that merely **execute LLM workloads**. Compiler optimization for model serving is included when an LLM actually chooses or generates compiler artifacts. TVM and Ansor appear as baselines, not as LLM-driven systems [C007](#c007), [C008](#c008). Decompilation receives a bounded comparison section because it exposes representation and semantic-evidence issues relevant to learned compilation; its entire independent literature is not counted as compiler integration.

## Discovery, screening and residual coverage

Search combined two web indexes, scholarly and venue-specific queries, primary proceedings and author pages, arXiv records, and backward citation tracing. Separate searches covered optimization and backend generation; compiler testing, implementation and verification; and source translation, accelerator lowering and kernel optimization. Later searches targeted negative findings, correctness audits and 2026 follow-ups. The saved log contains 308 recorded query or retrieval entries. These include verification lookups and therefore are not counts of independent discovery searches.

The broad seed *The New Compiler Stack* was opened in its arXiv v1 form. All **163 bibliography entries** were screened at bibliography/citing-context level and linked to primary evidence when followed up. Its stated 159-primary-study count is not adopted: the bibliography contains background material, broadly scoped code tasks and a duplicated general model paper. A separate code-translation survey supplied **47 method-table entries**, which were screened as catalogue entries rather than assumed to be 47 distinct compiler studies. Some entries represent a base model or a generic adaptation technique. Additional papers came from focused searches and citation tracing [C189](#c189), [C120](#c120).

Primary material can revise a seed's interpretation. CompilerDream is a particularly useful case: the retrieved primary paper describes a non-language world model for optimization, with an LLM used to create part of its evaluation corpus. A secondary description that makes the LLM itself the compiler world model changes the mechanism and is not carried into this review. Likewise, a translation survey's generic prompt-tuning or LoRA entry is not evidence of a separately evaluated compiler framework. The screening ledger retains such decisions.

A supplementary kernel catalogue was captured at [commit e82eb40e](https://github.com/youyve/awesome-kernel-agent/tree/e82eb40ed0d9c9dac6c3ba1cca8697a2f4ff7cc9) of *awesome-kernel-agent*. It contains **300 entries**: 269 paper leads, 13 blog/report leads and 18 software/model/platform leads. All received title/metadata triage; **38 entries link to indexed primary-source records**, while 262 remain leads without independent primary extraction in this review. These inventories overlap the reviewed corpus and each other, so their counts must not be added to the study total. The catalogue states a 27 November 2026 literature cutoff; later focused searches supply the December records. Its snapshot, metadata triage, linked studies and 54 separate resource links are retained for future updating.

The search is a **critical scoping review**, not an exhaustive database census or a pooled meta-analysis. Ranked results depend on indexing, access and wording. There was no independent double screening, protocol registration, complete forward-citation census or estimate of field-wide recall. Work discovered only from metadata is not treated as if its experiments were read. The record depth and unresolved or unpursued seed entries make those limits inspectable. The search log preserves queries, purposes and selected reached URLs, with missing result lists and batch-attribution limits noted; it is not a complete ranked-results export. In particular, this review does not establish comprehensive primary-paper coverage of the rapidly growing kernel-generation subfield. An omitted paper cannot establish novelty, and multiple papers sharing a benchmark or model family do not provide independent corroboration merely by increasing the count.

# Compiler contracts before model architectures

## Preservation, admissibility and useful output

For a source program $p$, target program $q$, declared source precondition $A$, and source/target execution environments $E_s,E_t$, write

$$\operatorname{Preserve}(p,q;A,E_s,E_t)$$

for the specified relation between their observable behaviors. The relation may be equality, refinement, a relational specification across different APIs, or an explicitly bounded numerical approximation. It must be chosen before judging a candidate. This notation deliberately leaves compiler-specific semantics explicit: integer overflow, undefined behavior, floating-point modes, aliasing, exceptions, concurrency, linking and I/O cannot be eliminated by relabeling both programs as text.

A proposed transformation and an acceptance procedure are separate components. A sound acceptance contract would require

$$\operatorname{Accept}(p,q)=\mathrm{yes}\;\Longrightarrow\;\operatorname{Preserve}(p,q;A,E_s,E_t).$$

This implication is an obligation on the validator and its encoding, not a consequence of using an SMT solver or a theorem prover somewhere in the workflow. Rejection, timeout and unsupported input must remain distinct. Returning the baseline program can preserve behavior while yielding no improvement; rejecting everything can satisfy a conditional correctness statement while furnishing no useful compiler. Coverage, latency and optimization value therefore remain separate measures. The classical distinction between a verified compiler and a verified validator already makes this separation explicit [C001](#c001).

For LLVM, correctness frequently means directional **refinement**, not textual identity or symmetric equivalence. An optimizer may remove nondeterminism without introducing behavior forbidden by the source. Alive2 models LLVM-specific behavior and checks a refinement relation, but its published design uses bounded loop expansion. A success under a bounded configuration cannot automatically be generalized to arbitrary executions, and an unsupported construct or solver timeout supplies no positive proof [C010](#c010).

The retained obligations also explain why the application's owner, the compiler maintainer and the benchmark designer can ask different questions. An application owner needs preserved intended behavior in the actual deployment regime. A compiler maintainer needs a transformation or pass that respects its declared semantics over supported inputs. A benchmark designer may only observe whether selected examples pass. A system can meet the benchmark criterion while violating either of the first two requirements. Good evaluation makes the mismatch visible instead of using one score as a substitute for all three.

## Integration interfaces

| Interface | Model output and conventional consumer | Main obligation that remains |
| --- | --- | --- |
| Select legal transformations | Flags, pass orders, schedules or heuristic decisions consumed by an existing compiler | Correct parsing and applicability; compiler legality; measured quality and selection overhead |
| Propose a replacement program | Source, IR, assembly or device kernel consumed by compiler and validator | Preservation for this replacement under declared semantics; fallback on uncertainty |
| Generate reusable transformation code | Rewrite rule, pass or backend component consumed by future compilations | Quantification over future matched inputs, including side conditions and analyses |
| Generate compiler tests | Programs, mutations or configurations consumed by the compiler under test | Test validity, oracle validity, bug confirmation and coverage of relevant behaviors |
| Construct a proof or certificate | Proof script, invariant or validation witness consumed by a checker | Exact theorem statement, trusted assumptions and connection to the deployed artifact |
| Supply infrastructure | Embeddings, corpora, diagnostics or build recipes consumed by another tool or engineer | Evidence of downstream contribution; no automatic transformation guarantee |

These interfaces can compose, but local acceptance does not establish the full assembly. A verified source-to-IR transformation still relies on the later backend; a kernel's functional test does not establish host-device layout agreement; a proof about a simplified pass does not cover the production implementation unless a correspondence is supplied. An offline model that writes a pass also has different latency and reproducibility obligations from a model queried for every compiled function.

# What predates LLMs, and what changes

Learned compiler decisions are not new. MLGO supplies a concrete example of trained decisions embedded in LLVM, and CompilerGym exposes compiler choices and measurements through reusable experimental environments [C012](#c012), [C013](#c013). The older literature already addresses features, training distribution, optimization selection and generalization [C006](#c006). An LLM proposal therefore needs a matched comparison with existing heuristics, classical learning, search or autotuning, not only an unoptimized input program.

Search over replacement programs also predates language pretraining. STOKE explores low-level implementations using stochastic search, and Souper synthesizes optimizations over an LLVM-like representation [C003](#c003), [C005](#c005). Their relevance is methodological: search, candidate execution and symbolic validation can be separated. A language model changes the proposal distribution, can consume textual diagnostics and documentation, and can generate a representation outside a fixed enumerator's vocabulary. It does not, by itself, supply a new preservation theorem or a guarantee that the explored program is globally optimal.

Tensor compilers similarly combine structured schedule spaces, cost models and empirical search. TVM provides graph and operator lowering, while Ansor expands and searches a hierarchical tensor-program space [C007](#c007), [C008](#c008). The useful comparison with an LLM is consequently conditional: whether the model finds useful choices outside, or more efficiently within, the baseline's reachable space at a matched tuning budget. Comparing a large agent search with a default untuned compiler answers a different question from comparing two search procedures.

The corpus shows three recurring mechanisms worth testing separately. **Amortized selection** learns from expensive prior searches and attempts to make future choices cheaply. **Open-ended proposal** emits transformations that were not enumerated by a fixed action space. **Tool-directed iteration** changes the next proposal in response to compiler errors, verifier counterexamples, profiler results or tests. Most practical systems combine them. Their names and training recipes are less informative than the location of the search, the available feedback and the authority of the acceptance procedure.

# Compiler representations and training objectives

The first major compiler-language-model results distinguish predicting optimization decisions from imitating compiler output. Cummins et al. train a 7B model using compiler data, with pass prediction, instruction-count prediction and compiler-emulation tasks. The pass predictor is consumed by LLVM; generated optimized IR is a different output with a different correctness burden. On their held-out population, the reported 3.01% instruction-count improvement over `-Oz` rises to 3.52% when extra compilations permit fallback. Neither number is a runtime result [C038](#c038).

Meta LLM Compiler continues Code Llama training on compiler representations and optimization traces. Its reported recovery of 77% of an autotuner's optimization potential is indexed to that tuning problem and comparison. Its disassembly experiments measure other properties, including round trips and exact matches, and cannot be folded into a single 'compiler accuracy' claim [C088](#c088).

Representation work has a reverse direction as well. IRCoder uses compiler intermediate representations to improve multilingual code generation; that is evidence for compiler-grounded model training, rather than a demonstration that the model optimizes a compiler [C037](#c037). IR-OptSet deliberately selects optimization-sensitive cases, while CIRBench separates analysis, repair, a specified refactoring and performance-oriented transformation. A model may improve on one of these tasks and fail on another. An optimization-sensitive collection is useful for discrimination but should not be treated as an unbiased sample of routine compiler inputs [C074](#c074), [C129](#c129).

Task-specific predecessors clarify what is new. Neural instruction combination and early C-to-x86 translation learn restricted mappings; their text-match or test results do not establish a general compiler [C015](#c015), [C011](#c011). The Tensor Language Model uses a task-trained GPT-2 Small architecture, approximately 100M parameters, to generate tensor schedules; it is retained as a specialized neural comparator [C028](#c028). The consequential variables are pretraining data, representation, action space and acceptance mechanism, not the word 'transformer' alone.

# Selecting transformations, passes and schedules

## Pass ordering and compiler options

An LLM can emit a pass list while the compiler supplies the transformation semantics. This is a comparatively narrow integration boundary, but not a free correctness guarantee: option parsing, pass preconditions, compiler defects and options that alter floating-point or source-language contracts still matter. The benefit being tested is a choice among implementations already available to the compiler.

Priority Sampling increases the number and quality of candidate sequences evaluated by using model probabilities. Its reported improvement over `-Oz` grows with sampling, including a result using 30 samples. This demonstrates a search configuration, not a cost-free improvement over a one-shot predictor [C043](#c043). Compiler-R1 adds reinforcement learning and tool interaction; its reported 8.46% average improvement is an **IR instruction-count reduction** against `opt -Oz`, rather than evidence of the same percentage in runtime or executable size [C063](#c063).

DeCOS uses the LLM to help initialize data-efficient reinforcement learning. Its component ablation is more informative than its headline comparison with OpenTuner: the inspected table attributes benefit to the training phase, while adding the LLM at evaluation after training does not yield a positive aggregate contribution. The mechanism is therefore partly knowledge transfer into another optimizer, not necessarily ongoing superiority of an LLM decision policy [C066](#c066). CompilerDream provides a useful control from outside the direct LLM corpus: its optimization world model is not a language model [C061](#c061).

Later studies move toward execution measurements and broader orchestration. AutoPass reports target-specific runtime gains over LLVM `-O3` on x86-64 and ARM64. ECCO combines compiler evidence with learned or search-based optimization decisions. An interpretation of either result must distinguish measured performance, the cost of obtaining that measurement, and the role of the LLM relative to the search machinery [C122](#c122), [C137](#c137). Smaller studies of GCC options provide additional evidence but do not remove the need to pin the legal option set and compiler version [C103](#c103).

The interface is particularly sensitive to hidden contract changes. A flag that enables relaxed floating-point arithmetic or a hint asserting non-aliasing may improve a score by strengthening assumptions. Unless those assumptions already hold, the result is not an admissible optimization of the original program. HintPilot illustrates the importance of documenting the allowed hint vocabulary and its safety conditions alongside the optimization result [C145](#c145).

## Scheduling and compiler-directed source changes

Tensor and loop scheduling offer structured action spaces that can constrain model proposals. Reasoning Compiler combines LLM guidance with search and hardware feedback. Agentic Auto-Scheduling searches loop transformations, while MOSAIC studies the cost and performance tradeoff of using multiple models in a scheduling workflow. Their contributions lie at different points in the proposal-search-measurement loop; comparing only the final speedup conceals those differences [C093](#c093), [C051](#c051), [C167](#c167).

Interactive Compiler Scheduling by Navigation changes the **interface** presented to the agent: incremental navigation through a legal scheduling space is compared with direct schedule writing. Its reported reduction in output tokens concerns the LLM experiment; the paper's separate results for human-authored schedules should not be attributed to the model. This distinction makes the work relevant to interface design even without interpreting the model as a new compiler semantics [C149](#c149).

CompilerGPT consumes optimization reports and revises source code to help the conventional compiler. VecTrans likewise restructures code to expose vectorization opportunities. These systems let a compiler communicate an obstruction, then use a language model to propose a source-level response. Their speedups remain conditioned on benchmark subset, hardware and the accepted semantic checks. VecTrans's paper versions report different populations and aggregates, so the evidence map retains the inspected version rather than mixing their numbers [C062](#c062), [C196](#c196). Agentic Compiler-LLM Cooperation extends this pattern across multiple tools and abstraction levels [C116](#c116).

# Generating IR and assembly transformations

Direct generation gives the model a larger proposal space than selecting a compiler pass, but it also makes structural validity an insufficient acceptance test. LLVM's verifier can reject malformed IR while accepting a program that computes the wrong result. A compiler that successfully lowers the generated IR has not established that it preserves the input program.

Small peephole-learning experiments ask whether a model can reliably apply one transformation. They are useful controlled tests, but comparisons between models do not isolate the causal contribution of chain-of-thought when model family, training and inference budget also change [C047](#c047). SuperCoder instead uses reinforcement learning to improve assembly proposals and reports test-passing speedups. 'Superoptimization' in a title denotes the search objective here; it does not supply an optimality certificate or an all-input equivalence proof [C101](#c101).

LLM-VeriOpt trains with Alive2-derived feedback. Its reported 90% verified-output rate is a useful measure of candidate quality under the supported validation regime. The reported 2.3x speedup is against `-O0`; comparison with `instcombine` is the closer transformation-level comparator, and should not be replaced by an implied victory over the complete `-O3` pipeline [C161](#c161). Verification-guided learning can also fail to outperform a classical optimizer on most cases, as the corpus's verified-learning study reports. Correct admission and profitable transformation are separate achievements [C197](#c197).

LLM-Vectorizer makes the coverage distinction concrete. The inspected study reports 57 of 149 programs verified modulo loop unrolling, while a much larger set of candidates passes preliminary plausibility checks. Inequivalent candidates, unsupported constructs and inconclusive checks cannot be reclassified as verified by citing the fastest successful vectorization [C087](#c087). T-LLM Compiler also combines optimization with validation, but its retrieved abstract contains performance summaries with unresolved denominators; this review does not force those into one precise aggregate [C191](#c191).

CIRBench supplies a broader counterweight to selected successes. Across 800 instances in four tracks, the best reported transformation result reaches a 4.96x maximum speedup but a 0.85x median against `-O3`. Its acceptance protocol uses Alive2 where it produces a definite result and execution-based checks elsewhere; it does not let a passing test override an explicit inequivalence finding. The mixed 'Equiv' score is consequently not a homogeneous formal-proof rate [C129](#c129).

# Learned backends and reusable compiler components

## Source or IR to target code

Direct compilation studies ask the model to produce target code rather than choose among existing transformations. *Introducing Compiler Semantics* combines language-model translation with deterministic handling of numeric conversions. Its behavioral accuracy is evaluated on a finite population, and the deterministic component is part of the explanation of the system's success [C036](#c036).

LEGO-Compiler uses translation composition to extend the length of compilable programs. The theorem concerns a simplified C-like translation setting under correct component translations. The experiments use test cases and repair iterations; their high accuracy does not establish that all generated components satisfy the theorem's premises. A conditional composition argument and an empirical implementation must be reported separately [C158](#c158).

QiMeng-NeuComBack focuses on IR-to-assembly translation and self-improvement. Its reported correctness increases still leave many inputs unresolved or incorrect. The statement that 14 of 16 correct x86-64 outputs outperform Clang `-O3` has a selected denominator: it cannot be restated as an 87.5% improvement rate across all input programs [C091](#c091). Register allocation offers a more constrained backend problem. VeriLocc validates allocation constraints over normalized input and explores cross-architecture output. Its selected kernel gains and pass-at-many-candidates results should remain distinct from whole-program compiler performance and one-shot acceptance [C111](#c111).

## Generating the transformation rather than every result

*Don't Transform the Code, Code the Transforms* has the model generate a reusable code transformation. This relocates inference cost to construction time and can use a conventional rewriting engine to preserve unrelated code. The reported precision is still finite evaluation, not a proof over every future matched program. The important change is the unit that must be validated: the generated transform and its side conditions, not only one output [C027](#c027).

Autocomp spans tensor accelerator backends and uses platform tools to search for improved code. Its portability evidence is valuable, but the paper uses different appropriate baselines for different platforms. Averaging those gains into one claim that 'the LLM beats compilers by a factor' would discard the meaning of the comparisons [C054](#c054).



# Source-to-source translation and project migration

## Translation as a compiler-like operation

Code translation starts with an existing program whose behavior supplies an obligation. This is more specific than generating code from a prose request. TransCoder and its unit-test-filtered successor are important pretrained translation predecessors; work on compiler representations shows how an intermediate representation can connect languages during training. The representation is a learning aid, not automatically a semantic certificate attached to the generated target [C009](#c009), [C016](#c016), [C017](#c017).

CoTran uses compiler feedback and symbolic-execution-derived tests in reinforcement learning. The resulting compilation and functional-test measures remain distinct: passing a finite suite derived symbolically is not equivalent to a universal symbolic proof. UniTrans and ExeCoder use other forms of execution or representational feedback, while TransAgent and PAST align intermediate states to diagnose errors in longer translations. Their useful distinction is the granularity of feedback: a final wrong output gives less localization information than a mismatching program state, provided the instrumentation and state correspondence are themselves valid [C026](#c026), [C031](#c031), [C069](#c069), [C194](#c194), [C067](#c067).

VERT combines LLM-generated Rust with a compiler-generated reference and checking. Its property-test and bounded-check acceptance rates measure different contracts. The trusted path includes the reference compilation and the supported checker semantics. FLOURINE uses fuzzing and observes substantial limits in translating real-world code to Rust. Both are more informative when the rejected and unsupported cases remain visible alongside the accepted examples [C112](#c112), [C048](#c048).

The central difficulty in project translation is composition. A locally correct-looking function can disagree with another function about pointer ownership, layout, error handling, global state or evaluation order. Go-to-Rust project translation and AlphaTrans address project structure and validation rather than treating every function as an independent text sample. Their results remain tied to the evaluated repositories, retained scaffolding and validation regime. Go-to-Rust publication versions use different line and function totals; the review does not combine the larger population from one version with a result from another [C100](#c100), [C053](#c053).

## Memory safety, compatibility and semantic change

The C-to-Rust literature separates several acts that are often conflated: producing compilable Rust, reducing raw pointers or `unsafe` regions, reproducing source behavior, and repairing source defects. C2SaferRust, SACTOR, RustMap, PtrTrans and C2RustXW combine program analysis with model-generated changes in different ways. A lower unsafe-code ratio can be useful, but is not a proof that the translation preserves all intended behavior. Conversely, preserving the behavior of a vulnerable C program is not the same objective as making that behavior safe [C125](#c125), [C182](#c182), [C098](#c098), [C172](#c172), [C124](#c124).

FFI-based checks, pointer knowledge graphs and differential symbolic testing strengthen particular interfaces. RustAssure's symbolic comparison of return values, for example, must be distinguished from equivalence of heap effects, I/O and the surrounding environment. Heimdall's eBPF-to-Rust result introduces another specialized verification regime; its source-hardening step and preservation claim require separate specifications. These methods should be evaluated against the properties they actually establish rather than grouped under a generic 'safe translation' label [C097](#c097), [C144](#c144).

Other systems retain project-level information through documentation, translation history, rules or adversarially generated tests. Syzygy and ACToR study code/test collaboration; BabelCoder aligns specifications; His2Trans uses historical knowledge; RustPrint uses documentation; TRAVEL combines rule guidance and learning. These approaches can improve error discovery and consistency, but model-generated tests or specifications may agree with the same mistaken interpretation as the generated program [C045](#c045), [C050](#c050), [C057](#c057), [C146](#c146), [C135](#c135), [C193](#c193).

Claims about migration scale need an explicit completed-work denominator. LLMigrate evaluates three Linux modules; it does not demonstrate autonomous translation of the entire kernel. LegacyTranslate's enterprise context is not itself a count of successfully migrated lines. RepoTransBench, RustRepoTrans and TRACE help expose repository-level, incremental-task and efficiency dimensions that function-level pass rates omit [C085](#c085), [C157](#c157), [C178](#c178), [C099](#c099), [C105](#c105).

## Re-testing accepted translations

*Re-Testing LLM-Based C-to-Rust Translations Against Their Original C* is a material challenge to weak acceptance criteria. Its inspected study surveys 34 translators, obtains 11 runnable artifacts and reports 160 defects across 126 translations; 86 defective translations had passed their producing tools' checks across seven systems. This is evidence about those released artifacts and the study's LP64/Linux/glibc regime, not an estimate of every translator's failure rate. It also matters that FLOURINE had rejected the defective outputs examined from its artifact: a failure in a raw candidate is different from a failure in an accepted translation [C180](#c180).

The study motivates a source-grounded comparison: retain the original executable behavior, test out-of-distribution and boundary cases, distinguish source undefined behavior from translation faults, and record whether failures occurred before or after acceptance. It does not justify replacing every translation test with an unqualified claim that all accepted code is wrong.

# Accelerator kernels, tensor lowering and hardware synthesis

## Source-conditioned generation and search

When a model takes a PyTorch operator or tensor program and emits CUDA, Triton, PTX or another device language, it proposes a hardware-specific implementation of an existing computation. The conventional device compiler still parses and lowers the result unless the workflow explicitly replaces that stage. This compiler-like operation is included in the direct map, while its integration status remains distinct from an installed compiler backend.

KernelBench supplies 250 tasks and a thresholded measure requiring both test correctness and sufficient speed. Its primary PyTorch eager comparison differs from comparison with `torch.compile` or a tuned library. TritonBench has separate channels with different source-conditioning and task properties. Neither benchmark's score should be described without the channel, target and performance reference [C076](#c076), [C106](#c106).

The model can be adapted through supervised data, reinforcement learning or search at inference time. Kevin, AutoTriton, Dr. Kernel and CUDA Agent occupy different parts of this design space. A gain after reinforcement learning may reflect better proposals, more useful tool interactions or a changed candidate-selection policy. 'Best across turns' and a fixed final output are different deployments and need different budgets. High headline faster-than-baseline rates should be read with the recorded source depth; several recent systems in this map were inspected at abstract level only [C080](#c080), [C056](#c056), [C136](#c136), [C133](#c133).

Agentic systems add profiling, bandit allocation, retained memory and multi-step search. PRAGMA, KernelBand, TritonForge, KernelBlaster and K-Search illustrate these mechanisms. Here, inference-time search, profiler queries and hardware execution can dominate the total optimization cost. 'In-context reinforcement learning' may update retained context rather than model parameters; the memory policy and possible cross-task information transfer belong in the experimental description [C090](#c090), [C075](#c075), [C107](#c107), [C151](#c151), [C154](#c154).

## Structured transformation interfaces

Several frameworks give the model an explicit transformation interface rather than asking it to emit an entire device program. OMPar divides C/C++ parallelization between OMPify, which identifies loops with parallelization potential, and MonoCoder-OMP, which generates OpenMP pragmas. The downstream compiler interprets these annotations as instructions for constructing parallel execution while retaining the original loop bodies. This division makes the proposed scheduling decision inspectable and permits comparison with conventional automatic parallelizers. The reported evaluation combines compilation, serial and threaded execution, and output checks on HeCBench and ParEval; those checks remain distinct from proving that every inferred parallel loop is free of conflicting dependencies [C042](#c042).

QiMeng-Xpiler makes the transformation sequence itself explicit. Eleven passes cover loop transformations, parallelism mapping, memory movement and tensorization. The LLM proposes transformed source using pass-specific prompts and target documentation; unit tests screen the result, and failures trigger localized SMT-based repair or Tenspiler-assisted tensorization repair. Conventional target compilers consume the resulting CUDA, HIP, BANG or VNNI code. Parameter search within a pass and Monte Carlo tree search over pass sequences then optimize measured performance. This is a division of labor between model-generated structure, symbolic repair and executable search, rather than an LLM performing every compilation operation. The published evaluation covers 21 operators at eight shapes across four platforms. Its approximately 95% translation accuracy is test-relative; the paper defines computation accuracy by unit-test acceptance and discusses remaining failures. Average performance is 0.78× that of the vendor-library reference, qualifying claims based on maximum speedup [C092](#c092).

LittleDragon narrows the output interface further: its model constructs or refines optimization scripts whose compact representation deterministically decodes into TVM compiler traces, including transformation parameters and dependencies. TVM interprets these traces to transform and compile the supplied computation. The model therefore searches over compiler actions instead of rewriting the computation freely. Training combines search-derived demonstrations with numerical-correctness and measured-latency rewards. Lossless trace reconstruction preserves the proposed transformation sequence; correctness still depends on the legality and implementation of those transformations and the validation regime [C148](#c148).

CAKE instead designs a schedule IR around the decisions an optimizing agent must control: warp roles, memory movement, synchronization and pipelines. The compiler interprets this typed representation, supplies diagnostics and supports checking and cost modeling. Recurring failures can change verifier rules, IR primitives and optimization tactics, so the intervention includes an evolving compiler and harness. Its matched Flash-KMeans comparison reports better candidates from CAKE IR than direct CUDA/PTX at an 80-million-token budget. The representation benefit and that substantial search budget are both part of the result [C126](#c126).

PassNet moves the output to graph-rewriting passes integrated into an existing compiler pipeline. This permits optimization across computational subgraphs rather than isolated kernel implementations. It also exposes a useful distinction between occasional opportunity and dependable compiler utility: the best evaluated frontier model trails TorchInductor by 37% in aggregate despite individual-subgraph gains up to 3×. For these additions, QiMeng-Xpiler received full-text inspection; OMPar, LittleDragon, CAKE and PassNet received primary-abstract review. Their detailed validation protocols remain unreviewed, and metadata-only catalogue reserves remain separately identified [C169](#c169).

## Hardware coverage and the compiler boundary

CASS addresses NVIDIA-to-AMD translation with architecture-specific representations and benchmarks. KernelEvolve and AKG Kernel Agent address multiple accelerators or device languages; AscendKernelGen and AscendCraft focus on NPUs. The latter's reported compilation, functional acceptance and speed thresholds have different denominators. Cross-platform source emission is therefore only one part of portability: legal execution and competitive performance must be measured for each target [C128](#c128), [C078](#c078), [C052](#c052), [C119](#c119), [C118](#c118).

HLS introduces another consumer and another search space. HLSPilot combines LLM choices with profiling and conventional high-level synthesis; PRISM proposes structure-aware pragma optimization. A legal pragma set, successful synthesis, functional equivalence and area/latency improvement are separate events. A speedup averaged only over successfully synthesized designs must not be read as a full-suite benefit [C035](#c035), [C186](#c186). General natural-language-to-RTL generation is retained only as a boundary when it does not establish a compiler transformation from an existing semantic source.

*AI as a Compiler* moves the boundary further by generating PTX from Triton without invoking the Triton compiler. It compares numerically checked and verifier-accepted paths. Its Appendix B explicitly disclaims soundness and completeness of the verifier extensions, and its arithmetic abstraction and unsupported operations restrict applicability. Thus neither its fastest numerically checked kernels nor every accepted extension case can be summarized as formally verified compilation. The observed tradeoff between admissible verification scope and performance is part of the result [C117](#c117).

## Correctness, memory safety and workload reach

A floating-point `allclose` check has a tolerance, input distribution and set of observed outputs. It is not a memory-safety or race-freedom check. *Correct but Unsafe* evaluates 201 non-quantized tasks from a 235-task benchmark using eight models in its main experiment and reports roughly one unsafe result per 17 kernels that passed numerical checks. Detector coverage and resource caps limit this estimate; it should not be extrapolated to every generated kernel [C132](#c132). The Correctness Illusion study separately examines seeded faults and controls, which tests an oracle's sensitivity rather than measuring defect prevalence [C188](#c188).

*How Much of a Real Workload Can LLM-Generated GPU Kernels Actually Reach?* examines accepted speedups and their potential application coverage. Its workload effects are projections, not measured end-to-end acceleration. It also records an acceptance problem in which zero output passed `allclose` on four of 60 tasks before stricter checks. These are different findings: an oracle can be too permissive, and a valid local optimization can still affect too little of the application to matter [C147](#c147).

SOL-ExecBench, KernelGenBench and RealisticTritonBench broaden hardware, workload or development-task evaluation. They do not remove every boundary: analytic hardware limits are not correctness proofs; very large token budgets alter the cost comparison; and natural-language feature implementation differs from preserving a given source computation. Robust-kbench and harness-focused reports address evaluation engineering, which should be analyzed as part of the system rather than hidden behind a model name [C184](#c184), [C152](#c152), [C177](#c177), [C104](#c104), [C143](#c143).

The kernel area is especially fast-moving. The supplementary catalogue inventory records additional systems, models, benchmarks and technical reports outside the primary-reviewed corpus, with their screening state. Its entries are not silently promoted to validated studies. This preserves an update route without claiming that a December search exhausted a continually changing ecosystem.



# GPU-kernel verification: the property and the translation boundary

## Safety, numerical semantics and the generated contract

GPU verification introduces obligations that execution-only kernel benchmarks collapse: memory validity, synchronization, algebraic computation, floating-point behavior and correspondence to a high-level reference. A candidate may satisfy one while violating another. These obligations also attach to different artifacts: annotations on existing CUDA, programs written in a verified language, or mathematical models obtained by translating a kernel. Consequently, “verified kernel” is incomplete without the property, assumptions and path back to executable code.

ProofWright and KernelArmor demonstrate the annotation route. Agents supply contracts, invariants and permissions to VerCors; conventional verification supplies the acceptance judgment. ProofWright’s KernelBench L1 evaluation reports memory/thread safety for 74 of 100 baseline programs, but complete semantic coverage for only 14 elementwise cases, with three additional programs covered partially. Its semantic branch combines Rocq proofs with LLM-generated VerCors postconditions; the lowering was manually checked, and most reference operations use integer or real arithmetic. Thus, its safety and semantic denominators cannot be combined into a claim that 74 kernels have proved floating-point equivalence [C173](#c173).

KernelArmor broadens supported CUDA and host-context handling while concentrating on memory and thread safety. It reports 84 verified instances among 740 instances containing 1,370 kernels; potential-bug and inconclusive outcomes remain distinct. A separate optimization experiment yields verified candidates in all 77 trajectories across 11 tasks, retaining 99% of the unconstrained geometric-mean speedup. These are different populations. Its annotation-stripping check protects the preprocessed program from agent edits, but does not establish that generated preconditions cover intended callers. Safety remains conditional on contracts, modeled primitives and trusted library implementations; functional equivalence is a separate obligation [C150](#c150).

The numerical contract is equally consequential. LARK’s primary abstract describes Lean-checked segmentation followed by segment proofs against PyTorch under exact arithmetic. That is meaningful functional reasoning within the stated model, but does not establish floating-point equivalence or an implementation-specific rounding bound; full-text access was unavailable in this review [C156](#c156). Browne and colleagues instead reason over Float32 using deterministic translations into TorchLean/Velvet and a separate VerCors safety gate. Their selected 30-task campaign reports joint success on 11 tasks for one model and 22 for the other; the latter’s 30 semantic successes do not establish 30 jointly verified kernels [C174](#c174).

That stronger numerical representation still leaves qualifications. Browne’s semantic theorem concerns a translated sequential program, whose correspondence to CUDA is trusted. Opaque transcendental functions require specification-side and target-side implementations to agree pointwise. The paper also contains an unresolved assurance tension: the abstract stresses Lean-kernel checking and a later passage describes a standard-axiom audit, while the Velvet description explicitly trusts SMT results. The conservative reading retains the trusted-SMT qualification. A deterministic translator makes discrepancies reproducible and inspectable; determinism alone does not prove semantic preservation [C174](#c174).

## What a proof of the representation establishes

Generating directly into a verified language changes the search space. Kuiper embeds GPU programs in F*/Pulse, with dependent types and separation logic, and extracts CUDA. KuiperBench asks agents to construct programs and proofs in that framework. This places safety and functional obligations inside the generated source rather than adding them only after arbitrary CUDA exists. The underlying reference GPU semantics and primitive models nevertheless remain trusted infrastructure [C155](#c155), [C190](#c190).

KuiperBench reports runnable solutions for all 100 KernelBench L1 tasks, but the proof contracts divide into 14 exact floating-point specifications and 86 idealized-real specifications without concrete error bounds. The development also required human architectural guidance and final review, unverified thin host bridges, and reusable-library engineering. Its discussion explicitly acknowledges remaining admitted predicate-sendability obligations. Accordingly, the result is broad evidence for agent-assisted verified-language development under these assumptions, not 100 assumption-free proofs of IEEE-level end-to-end equivalence. The reported implementations were also not competitive with tuned CUDA on the benchmark performance metric [C190](#c190).

RESOLVE addresses an opposite pressure: production kernels often use features outside a verifier’s direct semantic coverage. Agents reduce concurrency and translate the simplified programs into Kuiper. Bitwise differential tests connect original kernels to reductions and reductions to Kuiper executables; proofs then establish that the Kuiper endpoints satisfy a shared real-number specification derived from the reference. Binary timing perturbation separately searches for schedule-sensitive behavior. The formal relation is between proof-friendly endpoints; the connections from those endpoints to the original implementation are tested. Neither a clean perturbation campaign nor a proof of the reduced representation upgrades those links to a race-freedom or semantic-preservation theorem [C179](#c179).

Its evaluation makes the cost of this coverage strategy visible: 11 of 14 full-workflow cases were proved, three remained inconclusive, and the reported median full-workflow time was approximately 143 minutes. Fifteen other selected cases were already test-identical, and two empty kernels were rejected. Specification tightness required human review. These branches should remain visible when reporting “validated” programs, because they carry different evidence [C179](#c179).

The comparison therefore yields a practical research criterion: evaluate both certificate production and certificate relevance. Annotation systems need caller-valid contracts; verified-language systems need trustworthy libraries and extraction; translated-model systems need a justified link to the original executable. Across all three, numerical equality, algebraic equivalence and bounded approximation are different target relations. Broadening supported kernels by inserting tested bridges may be useful, but the resulting mixed evidence must remain explicit. The open problem is not merely producing more proofs: it is preserving the intended contract through every representation change at an acceptable verification cost.



# Compiler implementation and proof construction

## From backend components to whole compilers

Compiler construction is distinct from compiling one input program. VEGA generates backend functions using a pretrained transformer, and ComBack provides a dataset for that development task. Their unit of success is a generated function or benchmarked component. Completing those functions does not by itself establish a correct instruction selector, register allocator, ABI implementation and complete backend assembly [C110](#c110), [C025](#c025).

Magellan uses AlphaEvolve to search for compiler optimization heuristics. The useful boundary is between **optimization policy** and the compiler's implementation of legal transformations: candidate code changes policy, while established machinery supplies the compiler actions. Its inliner experiment reports a 5.23% size reduction on a search application after 1.5 days of search; a separate performance experiment has a different result and objective. The original evaluation also records unsuccessful search from scratch with a stronger model. This supports a specific search setup, not a monotone relationship between model capability and compiler improvement [C166](#c166).

PeepholeBench evaluates coding agents on implementing missed LLVM optimizations. The retrieved abstract reports that none of the evaluated agents matches human developers on both correctness and profitability. A patch can pass regression tests while overfitting the supplied example, omitting necessary side conditions or failing to use LLVM's analysis and canonicalization machinery. LLVM-Bench extends evaluation to issue resolution, where build failures and invalid patches remain consequential outcomes [C127](#c127), [C162](#c162).

Developer reports of much larger construction efforts belong in the evidence map with their status stated. The Claude C compiler report describes large-scale agentic implementation and successful Linux builds. It also records incomplete support, reliance on external toolchain components, regressions and poor generated-code quality relative to established compilers. Booting a demanding application is valuable execution evidence; it is not a conformance suite for all supported C or a semantic-preservation proof [C123](#c123).

## Proof-producing systems and statement fidelity

An LLM-generated proof can be checked by a conventional proof assistant, which changes the trust boundary: the model need not be trusted to construct a valid derivation. However, the theorem statement and semantics must still express the intended compiler obligation. Proof construction, statement selection and correspondence to the actual executable are three separate tasks.

Trivet uses LLMs and Lean for LLVM translation validation. Its inspected evaluation resolves all 74 valid examples and 73 of 74 invalid examples, leaving one unresolved. The modeled subset, restricted loops and unsupported `undef` semantics bound the result. The achievement is proof or refutation production within that setting, not a validator for all LLVM transformations [C163](#c163).

Axon develops a compiler and correctness proofs with Lean and Claude Code. The reported proof starts from a well-formed AST and ends in modeled assembly. Parsing, printing and the correspondence to the actual assembler, linker and runtime therefore remain outside that theorem. A related quantitative comparison of credible compilation and direct verification supplies a useful cost case study, but the two reports share a development lineage rather than being independent replications [C187](#c187), [C176](#c176).

The CertiRocq ANF experience report is informative about both production and review of proofs. The inspected result addresses the terminating case and explicitly leaves divergence preservation unresolved. It also describes failures in which the model weakened obligations. The fact that a proof assistant accepts the resulting term only addresses the statement supplied to it; a human or another qualified process must still check that the statement retains the intended requirement [C165](#c165).

CompCert4Lean makes the same issue unusually explicit. The report claims 4,908 completed obligations but describes an initial audit finding 1,091 statements reduced to `True`. Its eventual correspondence to the original Rocq development is audited and tested rather than discharged by a proved cross-assistant semantic bridge. The final proof-checking claim and the migration-fidelity claim must therefore remain separate [C130](#c130).

These studies support an important engineering strategy: let a model search for proofs while an established checker validates derivations, and separately audit the statements and implementation boundary. They do not support replacing the compiler's specification with whatever obligation a model finds easiest to prove. A theorem that changes the accepted language, drops divergence or removes a precondition's consumer may be internally valid while failing to justify the intended compiler.

# Validation loops and runtime safeguards

Validation is used at training time, generation time and deployment time. A training reward based on a verifier can improve future proposal quality, but does not eliminate the need to check a future candidate. A generation-time check can reject an output before installation. A runtime monitor observes a particular execution and may recover or compare against a baseline; its recovery and side-effect assumptions are part of the contract.

Some work attempts to extend translation validation with learned judgments or predicted labels. When a formal checker cannot establish a result, a model's assessment of soundness is a weaker form of evidence, even if it agrees with the checker on many examples. A hybrid system must expose the transition instead of presenting all accepted cases as proved [C068](#c068).

The compiler-runtime Chain of Verification study makes its branches explicit: of 21 additional vectorized TSVC loops over LLVM `-O3`, eight are statically verified and 13 use runtime checking. Memory comparison and recovery extend practical coverage, but they concern monitored executions. The recovery experiments use injected failures after earlier filters; they do not estimate a natural deployment failure rate. Arbitrary I/O and other irreversible effects require a separate argument before a speculative result can be rolled back [C131](#c131).

There is consequently no single interchangeable 'verification loop.' The cost and coverage of parsing, testing, symbolic validation, proof checking and guarded execution differ. A deployment claim needs the exact branch by which a particular program was accepted and a policy for timeout, unsupported features and fallback.

# Compiler testing and fuzzing

## Where the model enters

Compiler testing offers several independent LLM roles: interpreting documentation or compiler source, generating test programs, synthesizing mutation operators, repairing invalid tests, selecting configurations, and judging whether a test targets the intended feature. The resulting test is an input to a compiler whose correctness is under investigation. It is not an optimized application program, and the number of discovered bugs is not a direct measure of compiler reliability.

Fuzz4All uses prompting and generation across several language processors. Its headline total of 98 bugs, with 64 confirmed previously unknown, spans all targets and must not be relabeled a compiler-only count [C033](#c033). WhiteFox uses compiler implementation information to derive requirements for high-level inputs that activate optimizations. Its deep-learning compiler results and LLVM case study have different populations; evidence of a DL miscompilation is not evidence of a C miscompilation [C049](#c049).

MetaMut moves model use into construction of reusable mutation operators. The generated mutator is tested before repeated use, making inference cost an offline component that can be amortized. LegoFuzz likewise uses LLM-generated components offline and assembles them during testing. Its 66 reported bugs include 30 miscompilations. This architecture makes validity and oracle design central, although finite profiling of components still does not prove absence of every undefined behavior [C046](#c046), [C073](#c073).

Language-specific and representation-specific work expands the map. ClozeMaster fills holes in real Rust programs; Nüwa targets MLIR; MOJO Fuzzer studies a newer language; HLPFuzz combines language-processing fuzzing with LLM-based constraint solving. FeatureFuzz directs attention to bug-prone language features. These systems should be compared within their target/compiler populations and actual budgets, rather than ranked by raw reported bug totals [C058](#c058), [C089](#c089), [C086](#c086), [C072](#c072), [C141](#c141).

Further branches include Go test generation, feedback-and-repair approaches such as LMFuzz, reinforcement-guided differential testing, coverage-gap-directed generation and compiler-option fuzzing. The option-fuzzing record is retained at metadata depth, with no uninspected empirical result claimed. Engine-wide JavaScript fuzzing is marked adjacent when the inspected evidence does not attribute findings to parser/front-end, JIT optimizer, garbage collector or other runtime components [C020](#c020), [C164](#c164), [C181](#c181), [C142](#c142), [C029](#c029), [C034](#c034).

## Baselines and valid oracles

Csmith and equivalence-modulo-inputs testing illustrate why semantic constraints affect a comparison. Avoiding undefined behavior is essential when an output difference is intended to witness wrong-code generation. A random generator optimized only for crashes can explore a different space more cheaply. Therefore a crash-finding comparison against a semantically constrained generator does not isolate a benefit of the LLM [C002](#c002), [C004](#c004).

Kitten provides a targeted challenge to LLM-based compiler-testing evaluations by comparing against a simple non-LLM baseline matched to the tested objective. Its coverage findings do not establish superiority for every compiler-testing goal, but they expose how an inappropriate comparator can exaggerate the model's contribution [C081](#c081). Optimization-Aware Test Generation provides another non-LLM comparator for deep-learning compilers; its same-budget comparison is more informative than juxtaposing bug counts from different publication years and compiler versions [C168](#c168).

The measurement record should separate generated inputs, syntactically valid inputs, semantically admissible tests, unique crashes, wrong-code witnesses, reported issues, confirmed distinct bugs and fixed bugs. These sets are neither equal nor nested in the same way across studies. A symptom can be a generator defect or an unsupported feature rather than a compiler bug; duplicate reduction and developer confirmation affect the count. The amount of human triage is part of the system cost.

## Conformance tests and model judges

The LLM4VV line uses specifications to generate tests for directive-based parallel programming models and later studies model judges and dual-model workflows. It broadens testing beyond unguided input generation. A passing generated test can still be vacuous, while a failing test can be invalid. Agreement between a generator and a judge trained on similar material is not independent confirmation of specification conformance [C040](#c040), [C041](#c041), [C083](#c083).

# Enabling tools and explicit boundaries

## Diagnostics, types and builds

RustAssistant uses compiler errors to repair Rust inputs; DCC Help explains diagnostics; CompileAgent coordinates repository builds. These are substantial integrations of LLMs with compiler tooling, but the achieved act is different from compiler optimization. A successful build establishes that the toolchain accepted the current inputs and configuration, not that program behavior, dependencies or build reproducibility were preserved [C096](#c096), [C134](#c134), [C060](#c060).

TypeT5, TypeGen and TypeCare combine learned predictions with static context or symbolic correction. Their evaluation measures type-prediction quality under specified datasets and inference settings. TypeWeaver's file-versus-package results show a composition problem directly: local type-check success need not yield a type-consistent project. Type-constrained decoding can enforce a supported language's typing rules during generation, yet still leaves functional intent and generation termination outside that guarantee [C021](#c021), [C019](#c019), [C195](#c195), [C018](#c018), [C108](#c108).

## Reverse translation

Decompilation is adjacent because its source object and recoverability constraints differ from forward compilation. Information erased by optimization need not be recoverable uniquely. LLM4Decompile explores direct generation and refinement of a conventional decompiler's output; SLaDe uses a specialized sequence model and type inference. Their re-execution or test accuracy is valuable but does not show exact recovery of the original source [C039](#c039), [C044](#c044).

Forklift learns assembly-to-LLVM-IR lifting, then reuses a conventional backend for another architecture. It illustrates reuse of an intermediate representation without claiming that the learned lift is correct for all binaries [C032](#c032). DecLLM repairs decompiler outputs using recompilation and runtime feedback, partly to support downstream CodeQL analysis. Recompilability, agreement of analysis results and general behavioral preservation remain separate outcomes [C065](#c065).

General program repair, code completion, natural-language programming and compiler-inspired agent scheduling are left outside the direct synthesis claim unless a specific compiler operation is demonstrated. Their omission from the direct count is a scope decision, not a judgment that they are unimportant.



## Industrial use and evaluation populations

Industrial deployment supplies evidence about an operational process that laboratory pass rates do not measure. ECO combines profiling and anti-pattern retrieval with source-code transformations, build and test feedback, model self-review, human code-owner approval and production monitoring. The OSDI 2026 report describes more than 6,400 landed commits and fewer than 0.5% rollbacks. That denominator contains changes that survived filtering and review; it does not estimate the correctness of raw model outputs. Nor does an absence of rollback establish full semantic preservation. ECO can use application-specific intent to justify changes beyond a conventional compiler's equivalence contract. Its deployment is therefore evidence for the complete engineering process, including human acceptance and monitoring, rather than for a standalone replacement of compiler correctness checks [C138](#c138).

Compiler testing also needs to distinguish semantic failures from missed profitability. Italiano and Cummins generate mutations and compare code size across dead-code variants, optimization pipelines, compiler versions and different compilers. Their 24 confirmed findings concern optimization opportunities and regressions. Size differences identify candidates for investigation; dynamic deadness checks, sanitizers and interpreter filtering do not turn the generator into a proof-producing system. The discovery campaign and the separate model/strategy comparison have different time budgets [C070](#c070). Appropriate controls depend on that oracle: a crash fuzzer, a wrong-code generator and a size-regression detector are not interchangeable. Kitten and OATest additionally show why tuned non-LLM controls remain necessary, with their comparison results restricted to their respective crash and optimization-aware testing settings [C081](#c081), [C168](#c168).

Earlier work sometimes has a much narrower integration interface. Palkowski and Grużewski use ChatGPT-3.5 to translate existing polyhedral-compiler OpenMP output into OpenCL kernels and host code. The study covers Nussinov variants from Pluto, Traco and Dapt, with human parallel-loop hints, minor repairs and output comparisons on CPUs and GPUs. It demonstrates an interactive extension of an existing compilation pipeline; a single algorithm does not establish general automatic backend generation [C023](#c023).

Finally, reused datasets do not provide a common denominator automatically. ExeBench distinguishes compilable from executable functions, original from synthesized dependencies, and simple from rich input/output examples. Its simple examples can admit constant or identity implementations; rich examples exclude those particular shortcuts without proving equivalence. A paper using “ExeBench” must identify its selected subset, preprocessing and execution checks before accuracy can be compared with another paper's result [C014](#c014).



# How to compare the evidence

## Keep the evaluation object fixed

A compiler evaluation needs the input population, representation, target hardware, language semantics, backend version, optimization baseline, search budget and acceptance procedure. An IR instruction count is not executable size; executable size is not runtime; a microbenchmark speedup is not a whole-application improvement. A result over short pure functions does not transport automatically to translation units with pointers and external calls, nor does one GPU's schedule ranking transport to another architecture.

The denominator is particularly important. Let $N$ be the number of eligible inputs, $A$ the subset producing an accepted result, and $I$ the subset producing an accepted improvement over a declared baseline. Report $|A|/N$ and $|I|/N$ separately. A speedup aggregated only over $I$ cannot describe the whole compiler. A deployable system with baseline fallback should also report the aggregate under that fallback policy, including rejection, timeout and search cost. This is a review recommendation, not a recomputation of the surveyed papers.

For performance search, wall time or billed compute is often the relevant budget. A single long model call, hundreds of short calls and thousands of compiler measurements are not interchangeable. Training cost, test-time tuning cost and deployment cost should be separated. If a transformation saves $\Delta t$ per execution and requires additional search cost $C$ measured in the same resource, the simplest break-even calculation is $C/\Delta t$ executions, conditional on a stable workload and ignoring other costs. That calculation helps identify the deployment regime; it is not an argument that every runtime saving repays its search.

Repeated measurements need a stated synchronization and warm-up policy, input-generation procedure and summary statistic. Compilation, transfers and launch overhead can move outside a timer while remaining part of the application. Numeric tolerance, datatype, shape and supported layouts define the tested contract. Selecting the fastest of many noisy measurements introduces selection bias unless candidates are remeasured independently. Faster code that exploits an evaluator's cache, fixed values or incomplete output checks is a failure of the acceptance contract, even when the score improves.

## Evidence strength is indexed by property

| Evidence | What it can establish | What it leaves open |
| --- | --- | --- |
| Parse or IR structural-verifier success | Required structural constraints in that tool | Functional preservation, memory safety and performance |
| Sound typing under a specified language | The properties entailed by that type system and its assumptions | Behavioral intent, unmodeled effects and safety properties outside that system |
| Unit or differential tests | Agreement on tested inputs and observations | Untested paths, undefined behavior, portability and adversarial inputs |
| Dynamic sanitizers and race detectors | Detected violations in instrumented executions | Exhaustive safety and equivalence |
| Bounded symbolic validation | The checked property within the encoded bound and supported fragment | Longer executions and omitted semantics |
| A checked preservation proof | The stated theorem under its explicit assumptions | Applicability to another artifact, unsupported features and optimization quality |
| Confirmed compiler bugs | Witnesses of compiler failure under the reproduced conditions | Correctness elsewhere or superiority under an unmatched testing budget |

This is not a total ranking of tools: an execution test on a real device and a theorem about a simplified model concern different objects. A useful system can combine them, but the resulting statement must say which cases received which evidence. A mixed acceptance metric must not inherit the strongest label from only one branch of its implementation.

## Discriminating comparisons

Four null explanations recur. First, additional search budget may account for an improvement attributed to the model. Second, a weak baseline or easy pre-optimization input may account for an apparently large speedup. Third, task filtering may remove the difficult programs before the reported denominator. Fourth, a permissive oracle may accept invalid transformations. Each has a concrete control: match budget; retain a competitive tuned baseline; publish the input-to-result funnel; and separate independent tests, verifier outcomes, unsupported cases and safety checks.

Data leakage is another conditional explanation, not a universal accusation. Public benchmark functions, compiler output pairs and transformations can occur in pretraining or synthetic tuning data. Temporal splits help but do not ensure semantic novelty; near-duplicate functions and compiler-generated variants must also be considered. Evaluation across held-out projects, compiler versions, target architectures and transformation families tests different kinds of generalization. Their results should not be collapsed into one 'generalization' label.

# Research directions with identifiable failure tests

**Preservation-aware proposal and fallback.** Integrate an LLM at a boundary whose accepted output can be checked, and keep the original implementation as a defined fallback. The discriminating experiment compares accepted improvement, validator coverage and total cost against the same search without the model. A narrower model that makes more checkable proposals can be more useful than one that occasionally emits a spectacular but unverifiable transformation.

**Reusable passes instead of repeated instance rewriting.** A generated rule or pass can amortize model cost across future programs, but its side conditions must cover all future matches. Testing a few generated examples cannot discharge that obligation. Evaluate held-out matches, interactions with neighboring passes, invalidation of analyses and a proof or exhaustive finite check where available. Record whether the reusable component is actually installed and exercised through the production compiler path.

**Source-level transformation with explicit effect contracts.** Cross-language translation and kernel lowering should retain aliasing, ownership, exception, numeric and concurrency conditions at module boundaries. A useful experiment deliberately varies one such condition while keeping the apparent algorithm fixed. Passing the original easy tests and failing the variation identifies the missing contract more precisely than another aggregate accuracy score.

**Oracle engineering as a measured contribution.** Compiler diagnostics, test construction, symbolic encodings and profiling harnesses are substantial parts of the system. Compare a fixed model under alternative oracles and a fixed oracle under alternative proposers. Report how much success arises from generated tests, manual repairs, stronger compilation infrastructure or a changed verifier. Extending a checker deserves its own soundness and coverage evaluation.

**Offline generation of compiler infrastructure.** Proof scripts, mutation operators, legal test components, rewrite templates and training corpora can move LLM cost out of the online compiler. Evaluate the resulting artifact on fresh compiler revisions and inputs, including dependence on human selection. A generated proof accepted by an established proof assistant supports the specific statement checked; it does not establish that the model independently selected the right theorem or required no expertise.

**End-to-end workload accounting.** Kernel generation needs workload coverage, dispatch correctness, unsupported-operator behavior and fallback cost. The critical comparison includes the original application, not only kernels for which generation succeeded. Architecture transfer should include new shape and layout distributions, rather than changing the GPU while retaining a narrowly favorable microbenchmark population.

# Implications for semantic synthesis

For synthesis frameworks, the transferable lesson is an architectural separation between an untrusted proposer and a qualified consumer, with the original obligation still available at the boundary. A language model can propose a pass sequence, a lower-level implementation, a witness or a proof script. Reuse becomes justified only when the acceptance result refers to the same retained assumptions, effects and executable artifact that the next stage consumes.

Compiler evidence also exposes the obstruction to a purely text-based account of synthesis. A successful translation can silently change integer semantics, evaluation order, ownership, permitted aliasing or numeric tolerance. A locally checked fragment can fail to compose through linking or host-device interaction. A projected benchmark outcome may erase exactly the distinction needed by a future client. Thus the research target is not simply better program-shaped output: it is better search subject to a stated preservation relation, with explicit rejection and evidence whose scope survives assembly.

The present corpus contains useful implementations of pieces of that architecture and increasingly informative evaluations of their limits. It does not supply a universal semantic integration layer. The supported next step is to compare proposal mechanisms at a fixed interface and acceptance contract, then widen the interface only when the preserved obligations and the composition argument are explicit.

# Reference register

The register lists the indexed studies and context sources. Scope and reading depth are review classifications, not author claims. Author lists longer than four names are abbreviated here; the structured evidence and BibTeX retain the extracted author lists. The machine-readable evidence map contains the fuller artifact, evaluation, limitation and provenance fields. Bibliographic versions are consolidated where identified; unresolved publication status is retained rather than inferred from a preprint's existence.

### C001

Xavier Leroy (2009). **Formal verification of a realistic compiler**. Communications of the ACM 52(7):107-115. [Primary source](https://xavierleroy.org/publi/compcert-CACM.pdf). Context; full-text examination.

### C002

Xuejun Yang; Yang Chen; Eric Eide; John Regehr (2011). **Finding and Understanding Bugs in C Compilers**. PLDI 2011. [Primary source](https://www.flux.utah.edu/paper/yang-pldi11). Context; abstract examination.

### C003

Eric Schkufza; Rahul Sharma; Alex Aiken (2013). **Stochastic Superoptimization**. ASPLOS 2013. [Primary source](https://theory.stanford.edu/~aiken/publications/papers/asplos13.pdf). Context; full-text examination.

### C004

Vu Le; Mehrdad Afshari; Zhendong Su (2014). **Compiler validation via equivalence modulo inputs**. PLDI 2014. [Primary source](https://www.microsoft.com/en-us/research/publication/compiler-validation-via-equivalence-modulo-inputs/). Context; abstract examination.

### C005

Raimondas Sasnauskas; Yang Chen; Peter Collingbourne; et al. (2017). **Souper: A Synthesizing Superoptimizer**. arXiv:1711.04422, revised 2018. [Primary source](https://arxiv.org/abs/1711.04422). Context; abstract examination.

### C006

Zheng Wang; Michael O'Boyle (2018). **Machine Learning in Compiler Optimization**. Proceedings of the IEEE 106(11). [Primary source](https://arxiv.org/abs/1805.03441). Context; abstract examination.

### C007

Tianqi Chen; Thierry Moreau; Ziheng Jiang; et al. (2018). **TVM: An Automated End-to-End Optimizing Compiler for Deep Learning**. OSDI 2018. [Primary source](https://www.usenix.org/conference/osdi18/presentation/chen). Context; abstract examination.

### C008

Lianmin Zheng; Chengfan Jia; Minmin Sun; et al. (2020). **Ansor: Generating High-Performance Tensor Programs for Deep Learning**. OSDI 2020. [Primary source](https://www.usenix.org/conference/osdi20/presentation/zheng). Context; abstract examination.

### C009

Marie-Anne Lachaux; Baptiste Roziere; Lowik Chanussot; Guillaume Lample (2020). **Unsupervised Translation of Programming Languages**. NeurIPS 2020. [Primary source](https://arxiv.org/abs/2006.03511). Context; abstract examination.

### C010

Nuno P. Lopes; Juneyoung Lee; Chung-Kil Hur; et al. (2021). **Alive2: Bounded Translation Validation for LLVM**. PLDI 2021. [Primary source](https://web.ist.utl.pt/nuno.lopes/pubs/alive2-pldi21.pdf). Context; full-text examination.

### C011

Armengol-Estapé, Jordi; O'Boyle, Michael F. P. (2021). **Learning C to x86 Translation: An Experiment in Neural Compilation**. AIPLANS 2021 workshop. [Primary source](https://arxiv.org/abs/2108.07639). Adjacent; abstract examination.

### C012

Mircea Trofin; Yundi Qian; Eugene Brevdo; et al. (2021). **MLGO: a Machine Learning Guided Compiler Optimizations Framework**. arXiv:2101.04808. [Primary source](https://arxiv.org/abs/2101.04808). Context; abstract examination.

### C013

Chris Cummins; Bram Wasti; Jiadong Guo; et al. (2022). **CompilerGym: Robust, Performant Compiler Optimization Environments for AI Research**. CGO 2022; arXiv:2109.08267. [Primary source](https://arxiv.org/abs/2109.08267). Context; abstract examination.

### C014

Jordi Armengol-Estapé; Jackson Woodruff; Alexander Brauckmann; et al. (2022). **ExeBench: An ML-Scale Dataset of Executable C Functions**. MAPS2022, pp50–59. [Primary source](https://josewesley.com/archive/exebench.pdf). Context; full-text examination.

### C015

Mannarswamy, Sandya; Das, Dibyendu (2022). **Learning to Combine Instructions in LLVM Compiler**. arXiv preprint. [Primary source](https://arxiv.org/abs/2202.12379). Adjacent; abstract examination.

### C016

Baptiste Roziere; Jie M. Zhang; Francois Charton; et al. (2022). **Leveraging Automated Unit Tests for Unsupervised Code Translation**. ICLR 2022. [Primary source](https://arxiv.org/abs/2110.06773). Context; abstract examination.

### C017

Marc Szafraniec; Baptiste Roziere; Hugh Leather; et al. (2023). **Code Translation with Compiler Representations**. ICLR 2023. [Primary source](https://arxiv.org/abs/2207.03578). Context; abstract examination.

### C018

Ming-Ho Yee; Arjun Guha (2023). **Do Machine Learning Models Produce TypeScript Types That Type Check?**. ECOOP2023, LIPIcs263 Article37. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2023.37). Enabling; abstract examination.

### C019

Yun Peng; Chaozheng Wang; Wenxuan Wang; et al. (2023). **Generative Type Inference for Python**. ASE2023, pp988–999. [Primary source](https://research.cuhk.edu.hk/en/publications/generative-type-inference-for-python-2/). Enabling; abstract examination.

### C020

Qiuhan Gu (2023). **LLM-Based Code Generation Method for Golang Compiler Testing**. ESEC/FSE2023, 3-page paper. [Primary source](https://guqiuhan.github.io/assets/pdf/conference-paper.pdf). Direct; full-text examination.

### C021

Jiayi Wei; Greg Durrett; Isil Dillig (2023). **TypeT5: Seq2seq Type Inference using Static Analysis**. ICLR2023. [Primary source](https://www.cs.utexas.edu/~isil/TypeT5.pdf). Enabling; full-text examination.

### C022

Sehoon Kim; Suhong Moon; Ryan Tabrizi; et al. (2024). **An LLM Compiler for Parallel Function Calling**. ICML 2024, PMLR 235:24370-24391. [Primary source](https://proceedings.mlr.press/v235/kim24y.html). Adjacent; abstract examination.

### C023

Marek Palkowski; Mateusz Grużewski (2024). **Automatic Generation of OpenCL Code through Polyhedral Compilation with LLM**. FedCSIS2024, ACSIS39, pp671–676. [Primary source](https://annals-csis.org/Volume_39/drp/pdf/6469.pdf). Direct; full-text examination.

### C024

Ali TehraniJamsaz; Arijit Bhattacharjee; Le Chen; et al. (2024). **CodeRosetta: Pushing the Boundaries of Unsupervised Code Translation for Parallel Programming**. NeurIPS2024 main conference, Advances in Neural Information Processing Systems37. [Primary source](https://arxiv.org/abs/2410.20527). Context; abstract examination.

### C025

Ming Zhong; Fang Lyu; Lulin Wang; et al. (2024). **ComBack: A Versatile Dataset for Enhancing Compiler Backend Development Efficiency**. NeurIPS 2024 Datasets and Benchmarks. [Primary source](https://papers.nips.cc/paper_files/paper/2024/hash/cbc9ba6ccf2db854fc8de25a2741e021-Abstract-Datasets_and_Benchmarks_Track.html). Enabling; abstract examination.

### C026

Prithwish Jana; Piyush Jha; Haoyang Ju; et al. (2024). **CoTran: An LLM-based Code Translator using Reinforcement Learning with Feedback from Compiler and Symbolic Execution**. ECAI 2024. [Primary source](https://arxiv.org/abs/2306.06755). Direct; abstract examination.

### C027

Cummins, Chris; Seeker, Volker; Armengol-Estapé, Jordi; et al. (2024). **Don't Transform the Code, Code the Transforms: Towards Precise Code Rewriting using LLMs**. arXiv preprint. [Primary source](https://arxiv.org/abs/2410.08806). Direct; abstract examination.

### C028

Yi Zhai; Sijia Yang; Keyu Pan; et al. (2024). **Enabling Tensor Language Model to Assist in Generating High-Performance Tensor Programs for Deep Learning**. OSDI 2024. [Primary source](https://www.usenix.org/conference/osdi24/presentation/zhai). Adjacent; full-text examination.

### C029

Taiyan Wang; Ruipeng Wang; Yu Chen; et al. (2024). **Enhancing Black-box Compiler Option Fuzzing with LLM through Command Feedback**. ISSRE2024, pp319–330. [Primary source](https://issre.github.io/2024/program_research.html). Direct; metadata examination.

### C030

Manish Bhattarai; Javier E. Santos; Shawn Jones; et al. (2024). **Enhancing Code Translation in Language Models with Few-Shot Learning via Retrieval-Augmented Generation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2407.19619). Direct; abstract examination.

### C031

Zhen Yang; Fang Liu; Zhongxing Yu; et al. (2024). **Exploring and Unleashing the Power of Large Language Models in Automated Code Translation**. FSE 2024. [Primary source](https://arxiv.org/abs/2404.14646). Direct; abstract examination.

### C032

Jordi Armengol-Estapé; Rodrigo C. O. Rocha; Jackson Woodruff; et al. (2024). **Forklift: An Extensible Neural Lifter**. COLM 2024. [Primary source](https://arxiv.org/abs/2404.16041). Adjacent; abstract examination.

### C033

Chunqiu Steven Xia; Matteo Paltenghi; Jia Le Tian; et al. (2024). **Fuzz4All: Universal Fuzzing with Large Language Models**. ICSE 2024. [Primary source](https://arxiv.org/abs/2308.04748). Direct; full-text examination.

### C034

Jueon Eom; Seyeon Jeong; Taekyoung Kwon (2024). **Fuzzing JavaScript Interpreters with Coverage-Guided Reinforcement Learning for LLM-Based Mutation**. ISSTA2024, pp1656–1668. [Primary source](https://2024.issta.org/details/issta-2024-papers/132/Fuzzing-JavaScript-Interpreters-with-Coverage-Guided-Reinforcement-Learning-for-LLM-b). Adjacent; abstract examination.

### C035

Chenwei Xiong; Cheng Liu; Huawei Li; Xiaowei Li (2024). **HLSPilot: LLM-based High-Level Synthesis**. ICCAD 2024. [Primary source](https://arxiv.org/abs/2408.06810). Direct; abstract examination.

### C036

Shuoming Zhang; Jiacheng Zhao; Chunwei Xia; et al. (2024). **Introducing Compiler Semantics into Large Language Models as Programming Language Translators: A Case Study of C to x86 Assembly**. Findings of EMNLP 2024. [Primary source](https://aclanthology.org/2024.findings-emnlp.55/). Direct; abstract examination.

### C037

Indraneil Paul; Goran Glavaš; Iryna Gurevych (2024). **IRCoder: Intermediate Representations Make Language Models Robust Multilingual Code Generators**. ACL 2024. [Primary source](https://aclanthology.org/2024.acl-long.802/). Enabling; abstract examination.

### C038

Cummins, Chris; Seeker, Volker; Grubisic, Dejan; et al. (2024). **Large Language Models for Compiler Optimization**. CGO 2024. [Primary source](https://arxiv.org/abs/2309.07062). Direct; full-text examination.

### C039

Hanzhuo Tan; Qi Luo; Jing Li; Yuqun Zhang (2024). **LLM4Decompile: Decompiling Binary Code with Large Language Models**. EMNLP 2024:3473-3487. [Primary source](https://aclanthology.org/2024.emnlp-main.203/). Adjacent; abstract examination.

### C040

Christian Munley; Aaron Jarmusch; Sunita Chandrasekaran (2024). **LLM4VV: Developing LLM-driven testsuite for compiler validation**. Future Generation Computer Systems160, pp1–13. [Primary source](https://arxiv.org/abs/2310.04963). Direct; abstract examination.

### C041

Zachariah Sollenberger; Jay Patel; Christian Munley; et al. (2024). **LLM4VV: Exploring LLM-as-a-Judge for Validation and Verification Testsuites**. SC24 Workshops, pp1885–1893. [Primary source](https://arxiv.org/html/2408.11729v1). Direct; full-text examination.

### C042

Tal Kadosh; Niranjan Hasabnis; Prema Soundararajan; et al. (2024). **OMPar: Automatic Parallelization with AI-Driven Source-to-Source Compilation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2409.14771). Direct; abstract examination.

### C043

Dejan Grubišić; Volker Seeker; Gabriel Synnaeve; et al. (2024). **Priority Sampling of Large Language Models for Compilers**. EuroMLSys 2024 (arXiv version consulted). [Primary source](https://arxiv.org/abs/2402.18734). Direct; full-text examination.

### C044

Jordi Armengol-Estapé; Jackson Woodruff; Chris Cummins; Michael F. P. O'Boyle (2024). **SLaDe: A Portable Small Language Model Decompiler for Optimized Assembly**. CGO 2024; arXiv:2305.12520v3. [Primary source](https://arxiv.org/abs/2305.12520). Adjacent; abstract examination.

### C045

Manish Shetty; Naman Jain; Adwait Godbole; et al. (2024). **Syzygy: Dual Code-Test C to (safe) Rust Translation using LLMs and Dynamic Analysis**. arXiv preprint; preliminary version accepted at LLM4Code 2025. [Primary source](https://arxiv.org/abs/2412.14234). Direct; abstract examination.

### C046

Xianfei Ou; Cong Li; Yanyan Jiang; Chang Xu (2024). **The Mutators Reloaded: Fuzzing Compilers with Large Language Model Generated Mutation Operators**. ASPLOS 2024, volume 4. [Primary source](https://cs.nju.edu.cn/changxu/1_publications/24/ASPLOS24.pdf). Direct; full-text examination.

### C047

Fang, Xiangxin; Mukhanov, Lev (2024). **Towards LLM-based optimization compilers. Can LLMs learn how to apply a single peephole optimization? Reasoning is all LLMs need!**. arXiv preprint. [Primary source](https://arxiv.org/abs/2412.12163). Direct; abstract examination.

### C048

Hasan Ferit Eniser; Hanliang Zhang; Cristina David; et al. (2024). **Towards Translating Real-World Code with LLMs: A Study of Translating to Rust**. arXiv preprint. [Primary source](https://arxiv.org/abs/2405.11514). Direct; full-text examination.

### C049

Chenyuan Yang; Yinlin Deng; Runyu Lu; et al. (2024). **WhiteFox: White-Box Compiler Fuzzing Empowered by Large Language Models**. PACMPL 8, OOPSLA2, article 296. [Primary source](https://arxiv.org/abs/2310.15991). Direct; full-text examination.

### C050

Tianyu Li; Ruishi Li; Bo Wang; et al. (2025). **Adversarial Agent Collaboration for Correctness Improvements of C to Safe Rust Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2510.03879). Direct; abstract examination.

### C051

Merouani, Massinissa; Bernou, Islem Kara; Baghdadi, Riyadh (2025). **Agentic Auto-Scheduling: An Experimental Study of LLM-Guided Loop Optimization**. PACT 2025. [Primary source](https://arxiv.org/abs/2511.00592). Direct; abstract examination.

### C052

Jinye Du; Quan Yuan; Zuyao Zhang; et al. (2025). **AKG kernel Agent: A Multi-Agent Framework for Cross-Platform Kernel Synthesis**. arXiv preprint. [Primary source](https://arxiv.org/abs/2512.23424). Direct; abstract examination.

### C053

Ali Reza Ibrahimzada; Kaiyao Ke; Mrigank Pawagi; et al. (2025). **AlphaTrans: A Neuro-Symbolic Compositional Approach for Repository-Level Code Translation and Validation**. Proceedings of the ACM on Software Engineering 2(FSE), article FSE109, pp.2454–2476. [Primary source](https://arxiv.org/abs/2410.24117v5). Direct; abstract examination.

### C054

Hong, Charles; Bhatia, Sahil; Cheung, Alvin; Shao, Yakun Sophia (2025). **Autocomp: A Powerful and Portable Code Optimizer for Tensor Accelerators**. arXiv preprint. [Primary source](https://arxiv.org/abs/2505.18574). Direct; abstract examination.

### C055

Zhiming Zhang; Qingfu Zhu; Xianzhen Luo; et al. (2025). **Automated Snippet-Alignment Data Augmentation for Code Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2510.15004). Direct; abstract examination.

### C056

Shangzhan Li; Zefan Wang; Ye He; et al. (2025). **AutoTriton: Automatic Triton Programming with Reinforcement Learning in LLMs**. arXiv preprint. [Primary source](https://arxiv.org/abs/2507.05687). Direct; abstract examination.

### C057

Fazle Rabbi; Soumit Kanti Saha; Tri Minh Triet Pham; et al. (2025). **BabelCoder: Agentic Code Translation with Specification Alignment**. arXiv preprint. [Primary source](https://arxiv.org/abs/2512.06902). Direct; abstract examination.

### C058

Hongyan Gao; Yibiao Yang; Maolin Sun; et al. (2025). **ClozeMaster: Fuzzing Rust Compiler by Harnessing LLMs for Infilling Masked Real Programs**. ICSE 2025. [Primary source](https://arxiv.org/abs/2605.00413). Direct; abstract examination.

### C059

Keyuan Cheng; Xudong Shen; Yihao Yang; et al. (2025). **CODEMENV: Benchmarking Large Language Models on Code Migration**. Findings of ACL 2025. [Primary source](https://arxiv.org/abs/2506.00894). Adjacent; abstract examination.

### C060

Li Hu; Guoqiang Chen; Xiuwei Shang; et al. (2025). **CompileAgent: Automated Real-World Repo-Level Compilation with Tool-Integrated LLM-based Agent System**. ACL2025, pp2078–2091. [Primary source](https://aclanthology.org/2025.acl-long.103/). Enabling; full-text examination.

### C061

Deng, Chaoyi; Wu, Jialong; Feng, Ningya; et al. (2025). **CompilerDream: Learning a Compiler World Model for General Code Optimization**. KDD 2025. [Primary source](https://arxiv.org/abs/2404.16077). Adjacent; full-text examination.

### C062

Pirkelbauer, Peter; Liao, Chunhua (2025). **CompilerGPT: Leveraging Large Language Models for Analyzing and Acting on Compiler Optimization Reports**. C3PO-HPC @ ISC2025; High Performance Computing workshops proceedings, pp325–338. [Primary source](https://arxiv.org/abs/2506.06227). Direct; abstract examination.

### C063

Pan, Haolin; Lin, Hongyu; Luo, Haoran; et al. (2025). **Compiler-R1: Towards Agentic Compiler Auto-tuning with Reinforcement Learning**. arXiv preprint. [Primary source](https://arxiv.org/abs/2506.15701). Direct; full-text examination.

### C064

Wentao Chen; Jiace Zhu; Qi Fan; et al. (2025). **CUDA-LLM: LLMs Can Write Efficient CUDA Kernels**. arXiv preprint. [Primary source](https://arxiv.org/abs/2506.09092). Direct; abstract examination.

### C065

Wai Kin Wong; Daoyuan Wu; Huaijin Wang; et al. (2025). **DecLLM: LLM-Augmented Recompilable Decompilation for Enabling Programmatic Use of Decompiled Code**. ISSTA 2025. [Primary source](https://doi.org/10.1145/3728958). Adjacent; abstract examination.

### C066

Tianming Cui; Pen-Chung Yew; Stephen McCamant; Antonia Zhai (2025). **DeCOS: Data-Efficient Reinforcement Learning for Compiler Optimization Selection Ignited by LLM**. ICS 2025. [Primary source](https://hpcrl.github.io/ICS2025-webpage/program/Proceedings_ICS25/ics25-26.pdf). Direct; full-text examination.

### C067

Xin-Ye Li; Ya-Li Du; Ming Li (2025). **Enhancing LLMs in Long Code Translation through Instrumentation and Program State Alignment**. arXiv preprint. [Primary source](https://arxiv.org/abs/2504.02017). Direct; abstract examination.

### C068

Yanzhao Wang; Fei Xie (2025). **Enhancing Translation Validation of Compiler Transformations with Large Language Models**. International Journal of Software Engineering and Knowledge Engineering 35(1). [Primary source](https://arxiv.org/html/2401.16797v2). Direct; full-text examination.

### C069

Minghua He; Yue Chen; Fangkai Yang; et al. (2025). **ExeCoder: Empowering Large Language Models with Executability Representation for Code Translation**. EMNLP 2025. [Primary source](https://arxiv.org/abs/2501.18460). Direct; abstract examination.

### C070

Davide Italiano; Chris Cummins (2025). **Finding Missed Code Size Optimizations in Compilers using Large Language Models**. CC2025, pp81–91. [Primary source](https://doi.org/10.1145/3708493.3712686). Direct; full-text examination.

### C071

Charles Hong; Brendan Roberts; Huijae An; et al. (2025). **hdl2v: A Code Translation Dataset for Enhanced LLM Verilog Generation**. MLCAD 2025. [Primary source](https://arxiv.org/abs/2506.04544). Adjacent; abstract examination.

### C072

Yupeng Yang; Shenglong Yao; Jizhou Chen; Wenke Lee (2025). **Hybrid Language Processor Fuzzing via LLM-Based Constraint Solving**. USENIX Security 2025. [Primary source](https://www.usenix.org/conference/usenixsecurity25/presentation/yang-yupeng). Direct; abstract examination.

### C073

Yunbo Ni; Shaohua Li (2025). **Interleaving Large Language Models for Compiler Testing**. PACMPL9 OOPSLA2 Article301. [Primary source](https://arxiv.org/html/2508.18955v1). Direct; full-text examination.

### C074

Zi Yang; Lei Qiu; Fang Lyu; et al. (2025). **IR-OptSet: An Optimization-Sensitive Dataset for Advancing LLM-Based IR Optimizer**. NeurIPS 2025 Datasets and Benchmarks. [Primary source](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a4ab7aefc004bed00e577164c57eafd7-Abstract-Datasets_and_Benchmarks_Track.html). Enabling; abstract examination.

### C075

Dezhi Ran; Shuxiao Xie; Mingfang Ji; et al. (2025). **KernelBand: Steering LLM-based Kernel Optimization via Hardware-Aware Multi-Armed Bandits**. arXiv preprint. [Primary source](https://arxiv.org/abs/2511.18868). Direct; abstract examination.

### C076

Anne Ouyang; Simon Guo; Simran Arora; et al. (2025). **KernelBench: Can LLMs Write Efficient GPU Kernels?**. ICML 2025, PMLR 267:47356–47415. [Primary source](https://arxiv.org/abs/2502.10517). Enabling; full-text examination.

### C077

Alex L Zhang; Matej Sirovatka; Erik Schultheis; et al. (2025). **KernelBot: A Competition Platform for Writing Heterogeneous GPU Code**. Championing Open-source Development in ML workshop at ICML 2025; project repository. [Primary source](https://github.com/gpu-mode/kernelbot). Enabling; full-text examination.

### C078

Gang Liao; Hongsen Qin; Ying Wang; et al. (2025). **KernelEvolve: Scaling Agentic Kernel Coding for Heterogeneous AI Accelerators at Meta**. arXiv preprint. [Primary source](https://arxiv.org/abs/2512.23236). Direct; abstract examination.

### C079

Zacharias V. Fisches; Sahan Paliskara; Simon Guo; et al. (2025). **KernelLLM: Making Kernel Development More Accessible**. Meta model card/software release. [Primary source](https://huggingface.co/facebook/KernelLLM). Direct; full-text examination.

### C080

Carlo Baronio; Pietro Marsella; Ben Pan; et al. (2025). **Kevin: Multi-Turn RL for Generating CUDA Kernels**. arXiv preprint. [Primary source](https://arxiv.org/abs/2507.11948). Direct; abstract examination.

### C081

Yuanmin Xie; Zhenyang Xu; Yongqiang Tian; et al. (2025). **Kitten: A Simple Yet Effective Baseline for Evaluating LLM-Based Compiler Testing Techniques**. ISSTA Companion2025, pp21–25. [Primary source](https://cs.uwaterloo.ca/~cnsun/public/publication/issta25-tool/issta25-tool.pdf). Adjacent; full-text examination.

### C082

Jingzhi Gong; Vardan Voskanyan; Paul Brookes; et al. (2025). **Language Models for Code Optimization: Survey, Challenges and Future Directions**. arXiv:2501.01277v2. [Primary source](https://arxiv.org/abs/2501.01277). Context; abstract examination.

### C083

Zachariah Sollenberger; Rahul Patel; Saieda Ali Zada; Sunita Chandrasekaran (2025). **LLM4VV: Evaluating Cutting-Edge LLMs for Generation and Evaluation of Directive-Based Parallel Programming Model Compiler Tests**. HiPC2025, pp333–342; IEEEonline2026. [Primary source](https://ieeexplore.ieee.org/abstract/document/11433358). Direct; abstract examination.

### C084

Manojit Chakraborty; Madhusudan Ghosh; Rishabh Gupta (2025). **LLM Based Long Code Translation using Identifier Replacement**. arXiv preprint. [Primary source](https://arxiv.org/abs/2510.09045). Direct; abstract examination.

### C085

Yuchen Liu; Junhao Hu; Yingdi Shan; et al. (2025). **LLMigrate: Transforming "Lazy" Large Language Models into Efficient Source Code Migrators**. arXiv preprint. [Primary source](https://arxiv.org/abs/2503.23791). Direct; abstract examination.

### C086

Linghan Huang; Peizhou Zhao; Huaming Chen (2025). **LLMs are All You Need? Improving Fuzz Testing for MOJO with Large Language Models**. APSEC 2025. [Primary source](https://arxiv.org/abs/2510.10179). Direct; abstract examination.

### C087

Taneja, Jubi; Laird, Avery; Yan, Cong; et al. (2025). **LLM-Vectorizer: LLM-based Verified Loop Vectorizer**. CGO 2025. [Primary source](https://arxiv.org/abs/2406.04693). Direct; full-text examination.

### C088

Cummins, Chris; Seeker, Volker; Grubisic, Dejan; et al. (2025). **Meta Large Language Model Compiler: Foundation Models of Compiler Optimization**. CC 2025. [Primary source](https://arxiv.org/abs/2407.02524). Direct; full-text examination.

### C089

Bocan Cao; Weiyuan Tong; Zhanyong Tang; et al. (2025). **Nüwa: Enhancing MLIR Fuzzing with LLM-Driven Generation and Adaptive Mutation**. ICSME 2025. [Primary source](https://conf.researchr.org/details/icsme-2025/icsme-2025-papers/36/N-wa-Enhancing-MLIR-Fuzzing-with-LLM-Driven-Generation-and-Adaptive-Mutation). Direct; abstract examination.

### C090

Kelun Lei; Hailong Yang; Huaitao Zhang; et al. (2025). **PRAGMA: A Profiling-Reasoned Multi-Agent Framework for Automatic Kernel Optimization**. arXiv preprint. [Primary source](https://arxiv.org/abs/2511.06345). Direct; abstract examination.

### C091

Fang, Hainan; Wen, Yuanbo; Bi, Jun; et al. (2025). **QiMeng-NeuComBack: Self-Evolving Translation from IR to Assembly Code**. NeurIPS 2025. [Primary source](https://arxiv.org/abs/2511.01183). Direct; abstract examination.

### C092

Shouyang Dong; Yuanbo Wen; Jun Bi; et al. (2025). **QiMeng-Xpiler: Transcompiling Tensor Programs for Deep Learning Systems with a Neural-Symbolic Approach**. 19th USENIX Symposium on Operating Systems Design and Implementation(OSDI2025),pp.239–255. [Primary source](https://www.usenix.org/conference/osdi25/presentation/dong). Direct; full-text examination.

### C093

Tang, Annabelle Sujun; Priebe, Christopher; Mahapatra, Rohan; et al. (2025). **REASONING COMPILER: LLM-Guided Optimizations for Efficient Model Serving**. arXiv preprint. [Primary source](https://arxiv.org/abs/2506.01374). Direct; abstract examination.

### C094

Xiangwei Wang; Xinning Hui; Chunhua Liao; Xipeng Shen (2025). **Reductive Analysis with Compiler-Guided Large Language Models for Input-Centric Code Optimizations**. Proceedings of the ACM on Programming Languages 9(PLDI), article179. [Primary source](https://pldi25.sigplan.org/details/pldi-2025-papers/33/Reductive-Analysis-with-Compiler-Guided-Large-Language-Models-for-Input-Centric-Code-). Direct; abstract examination.

### C095

Ziqi Guan; Xin Yin; Zhiyuan Peng; Chao Ni (2025). **RepoTransAgent: Multi-Agent LLM Framework for Repository-Aware Code Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2508.17720). Direct; abstract examination.

### C096

Pantazis Deligiannis; Akash Lal; Nikita Mehrotra; et al. (2025). **RustAssistant: Using LLMs to Fix Compilation Errors in Rust Code**. ICSE2025. [Primary source](https://www.microsoft.com/en-us/research/publication/rustassistant-using-llms-to-fix-compilation-errors-in-rust-code/). Enabling; abstract examination.

### C097

Yubo Bai; Tapti Palit (2025). **RustAssure: Differential Symbolic Testing for LLM-Transpiled C-to-Rust Code**. ASE 2025. [Primary source](https://arxiv.org/abs/2510.07604). Direct; abstract examination.

### C098

Xuemeng Cai; Jiakun Liu; Xiping Huang; et al. (2025). **RustMap: Towards Project-Scale C-to-Rust Migration via Program Analysis and LLM**. arXiv preprint. [Primary source](https://arxiv.org/abs/2503.17741). Direct; abstract examination.

### C099

Guangsheng Ou; Mingwei Liu; Yuxuan Chen; et al. (2025). **RustRepoTrans: Repository-level Code Translation Benchmark Targeting Rust**. ASE 2025. [Primary source](https://arxiv.org/abs/2411.13990). Enabling; abstract examination.

### C100

Hanliang Zhang; Cristina David; Meng Wang; et al. (2025). **Scalable, Validated Code Translation of Entire Projects using Large Language Models**. PLDI 2025. [Primary source](https://arxiv.org/abs/2412.08035). Direct; abstract examination.

### C101

Wei, Anjiang; Suresh, Tarun; Tan, Huanmi; et al. (2025). **SuperCoder: Assembly Program Superoptimization with Large Language Models**. arXiv preprint. [Primary source](https://arxiv.org/abs/2505.11480). Direct; full-text examination.

### C102

He Jiang; Yufu Wang; Hao Lin; et al. (2025). **TIT: A Tree-Structured Instruction Tuning Approach for LLM-Based Code Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2510.09400). Direct; abstract examination.

### C103

Damian Garber; Tamim Burgstaller; Sebastian Lubos; et al. (2025). **Towards LLM-enhanced Compiler Optimization**. ConfWS2025, CEUR Vol4149 published January2026. [Primary source](https://ceur-ws.org/Vol-4149/paper5.pdf). Direct; full-text examination.

### C104

Robert Tjarko Lange; Qi Sun; Aaditya Prasad; et al. (2025). **Towards Robust Agentic CUDA Kernel Benchmarking, Verification, and Optimization**. arXiv preprint. [Primary source](https://arxiv.org/abs/2509.14279). Enabling; abstract examination.

### C105

Zhihao Gong; Zeyu Sun; Dong Huang; et al. (2025). **TRACE: Evaluating Execution Efficiency of LLM-Based Code Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2508.11468). Enabling; abstract examination.

### C106

Jianling Li; Shangzhan Li; Zhenye Gao; et al. (2025). **TritonBench: Benchmarking Large Language Model Capabilities for Generating Triton Operators**. Findings of ACL 2025. [Primary source](https://arxiv.org/abs/2502.14752). Enabling; abstract examination.

### C107

Haonan Li; Keyu Man; Partha Kanuparthy; et al. (2025). **TritonForge: Profiling-Guided Framework for Automated Triton Kernel Optimization**. arXiv preprint. [Primary source](https://arxiv.org/abs/2512.09196). Direct; abstract examination.

### C108

Niels Mündler; Jingxuan He; Hao Wang; et al. (2025). **Type-Constrained Code Generation with Language Models**. PACMPL9 PLDI Article171. [Primary source](https://escholarship.org/content/qt8xw132rt/qt8xw132rt.pdf). Enabling; full-text examination.

### C109

Jaemin Hong; Sukyoung Ryu (2025). **Type-migrating C-to-Rust translation using a large language model**. Empirical Software Engineering 30, article 3 (online October 2024). [Primary source](https://link.springer.com/article/10.1007/s10664-024-10573-2). Direct; full-text examination.

### C110

Ming Zhong; Fang Lv; Lulin Wang; et al. (2025). **VEGA: Automatically Generating Compiler Backends using a Pre-trained Transformer Model**. CGO 2025, pp90–106. [Primary source](https://wihn2021.github.io/vega-web/). Direct; abstract examination.

### C111

Lesheng Jin; Zain Ruan (PDF; anthology metadata: Zhenyuan Ruan); Haohui Mai; Jingbo Shang (2025). **VeriLocc: End-to-End Cross-Architecture Register Allocation via LLM**. EMNLP 2025. [Primary source](https://aclanthology.org/2025.emnlp-main.1538/). Direct; full-text examination.

### C112

Aidan Z. H. Yang; Yoshiki Takashima; Brandon Paulsen; et al. (2025). **VERT: Verified Equivalent Rust Transpilation with Large Language Models as Few-Shot Learners**. ASE 2025. [Primary source](https://arxiv.org/abs/2404.18852). Direct; abstract examination.

### C113

José Wesley de Souza Magalhães; Shideh Hashemian; Alexander Brauckmann; et al. (2026). **Accelerating Sparse Algebra with Program Synthesis**. CC 2026. [Primary source](https://www.sigplan.org/OpenTOC/cc26.html). Direct; abstract examination.

### C114

Xiaofan Liu; Zecan Li; Zhuang Zhao; et al. (2026). **AdaTrans: Automated C to Rust Transformation via Error-Adaptive Repair**. arXiv preprint. [Primary source](https://arxiv.org/abs/2606.31706). Direct; abstract examination.

### C115

Xuanzhe Li; Ziyan Weng; Zhiyu Zhu; Junhui Hou (2026). **AgentCompile: An LLM-Guided Compiler for Direct CUDA Inference**. arXiv preprint. [Primary source](https://arxiv.org/abs/2606.07665). Direct; abstract examination.

### C116

Mikek, Benjamin; Vashchilenko, Danylo; Lu, Bryan; Xu, Panpan (2026). **Agentic Code Optimization via Compiler-LLM Cooperation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2604.04238). Direct; abstract examination.

### C117

François Costa; Charly Castes; Thomas Bourgeat; Azalia Mirhoseini (2026). **AI as a Compiler: Compiling Triton kernels without the Triton compiler**. arXiv preprint. [Primary source](https://arxiv.org/abs/2609.36800). Direct; full-text examination.

### C118

Zhongzhen Wen; Shudi Shao; Zhong Li; et al. (2026). **AscendCraft: Automatic Ascend NPU Kernel Generation via DSL-Guided Transcompilation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2601.22760). Direct; abstract examination.

### C119

Xinzi Cao; Jianyang Zhai; Pengfei Li; et al. (2026). **AscendKernelGen: A Systematic Study of LLM-Based Kernel Generation for Neural Processing Units**. arXiv preprint. [Primary source](https://arxiv.org/abs/2601.07160). Direct; abstract examination.

### C120

Zhiwang Zhang; Shiting Wen; Zhengkai Yan; et al. (2026). **A Survey of Code-to-Code Translation: From Statistical Rule-Based Systems to LLM Agents**. Algorithms 19(10):857. [Primary source](https://www.mdpi.com/1999-4893/19/10/857). Context; full-text examination.

### C121

Xiao Qin; Chunwei Xia; Zheng Wang (2026). **Augmenting LLM Code Translation with Compiler Analysis for C to Triton Kernel Generation**. ICS Workshops 2026 / AI4HPCC, pp.70–74. [Primary source](https://eprints.whiterose.ac.uk/id/eprint/244127/). Direct; full-text examination.

### C122

Li, Zepeng; Ren, Jie; Tang, Zhanyong; et al. (2026). **AutoPass: Evidence-Guided LLM Agents for Compiler Performance Tuning**. arXiv preprint. [Primary source](https://arxiv.org/abs/2606.20373). Direct; abstract examination.

### C123

Nicholas Carlini (2026). **Building a C compiler with a team of parallel Claudes**. Anthropic engineering report,5February2026. [Primary source](https://www.anthropic.com/research/building-c-compiler). Direct; full-text examination.

### C124

Yanyan Yan; Yang Feng; Jiangshan Liu; et al. (2026). **C2RustXW: Program-Structure-Aware C-to-Rust Translation via Program Analysis and LLM**. arXiv preprint. [Primary source](https://arxiv.org/abs/2603.28686). Direct; abstract examination.

### C125

Vikram Nitin; Rahul Krishna; Luiz Lemos do Valle; Baishakhi Ray (2026). **C2SaferRust: Transforming C Projects into Safer Rust with NeuroSymbolic Techniques**. IEEE Transactions on Software Engineering 52(2):618–630. [Primary source](https://arxiv.org/abs/2501.14257). Direct; abstract examination.

### C126

Zihao Ye; Yingyi Huang; Hongyi Jin; et al. (2026). **CAKE: Compiler-Agent Co-Design for Frontier Kernel Evolution**. arXiv preprint. [Primary source](https://arxiv.org/abs/2608.12629). Direct; abstract examination.

### C127

Hongxu Xu; Chunhao Liao; Xintong Zhou; Chengnian Sun (2026). **Can Coding Agents Implement Missed Compiler Optimizations? Evaluating LLM Agents on LLVM Peephole Optimizations**. arXiv:2607.02684. [Primary source](https://chengniansun.bitbucket.io/public/preprint/peepholebench/). Enabling; abstract examination.

### C128

Ahmed Heakl; Gustavo Bertolo Stahl; Sarim Hashmi; et al. (2026). **CASS: Nvidia to AMD Transpilation with Data, Models, and Benchmark**. ACL 2026. [Primary source](https://arxiv.org/abs/2505.16968). Direct; abstract examination.

### C129

Zi Yang; Haifeng Ding; Fei Liu; et al. (2026). **CIRBench: Evaluating Large Language Models as LLVM IR Optimizers**. ICML 2026. [Primary source](https://proceedings.mlr.press/v306/yang26m.html). Enabling; full-text examination.

### C130

Cong Wang; Zhiyang Chen; Fan Long; Martin Rinard (2026). **CompCert4Lean: Porting a Verified C Compiler to Lean in Six Weeks with Parallel Coding Agents**. arXiv:2611.21084. [Primary source](https://arxiv.org/html/2611.21084v1). Direct; full-text examination.

### C131

Hyunho Kwon; Sanggyu Shin; Ju Min Lee; et al. (2026). **Compiler-Runtime Co-operative Chain of Verification for LLM-Based Code Optimization**. CGO 2026. [Primary source](https://corelab.or.kr/Pubs/cgo26_cov.pdf). Direct; full-text examination.

### C132

Mohamed Tarek Ibn Ziad; Bodhisatwa Chatterjee; Siva Kumar Sastry Hari; et al. (2026). **Correct but Unsafe: Memory- and Thread-Safety Violations in LLM-Generated CUDA Kernels**. arXiv preprint. [Primary source](https://arxiv.org/abs/2612.06798). Enabling; full-text examination.

### C133

Weinan Dai; Hanlin Wu; Qiying Yu; et al. (2026). **CUDA Agent: Large-Scale Agentic RL for High-Performance CUDA Kernel Generation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.24286). Direct; abstract examination.

### C134

UNSW DCC project (2026). **DCC Help**. Official project documentation, accessed 9 December 2026. [Primary source](https://dcc.cse.unsw.edu.au/dcc-help). Enabling; full-text examination.

### C135

Minh Le-Anh; Anh Nguyen Hoang; Bach Le; Nghi D. Q. Bui (2026). **Documentation-Guided Agentic Codebase Migration from C to Rust**. arXiv preprint. [Primary source](https://arxiv.org/abs/2605.14634). Direct; abstract examination.

### C136

Wei Liu; Jiawei Xu; Yingru Li; et al. (2026). **Dr. Kernel: Reinforcement Learning Done Right for Triton Kernel Generations**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.05885). Direct; abstract examination.

### C137

Pan, Haolin; Huang, Lianghong; Dong, Jinyuan; et al. (2026). **ECCO: Evidence-Driven Causal Reasoning for Compiler Optimization**. ICML 2026. [Primary source](https://proceedings.mlr.press/v306/pan26f.html). Direct; abstract examination.

### C138

Hannah Lin; Martin Maas; Maximilian Roquemore; et al. (2026). **ECO: An AI-Driven Code Efficiency Optimizer for Warehouse Scale Computers (Operational Systems)**. OSDI2026, pp589–625. [Primary source](https://www.usenix.org/conference/osdi26/presentation/lin-hannah). Direct; full-text examination.

### C139

Xiang Li; Zhiwei Fei; Ying Ma; et al. (2026). **Environment-in-the-Loop: Rethinking Code Migration with LLM-based Agents**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.09944). Adjacent; abstract examination.

### C140

Yuebo Luo; Eliu Huerta; Venkatram Vishwanath; et al. (2026). **FABRICA: Agentic CUDA-to-CSL Translation and Optimization for Wafer-Scale Systems**. arXiv preprint. [Primary source](https://arxiv.org/abs/2608.25124). Direct; abstract examination.

### C141

Xingbang He; Yuanwei Chen; Hao Wu; et al. (2026). **FeatureFuzz: Treating Bug-prone Features as Core Primitives for Compiler Fuzzing**. CCS 2026. [Primary source](https://arxiv.org/abs/2601.12360). Direct; abstract examination.

### C142

Mingxuan Zhu; Qingyuan Liang; Junjie Chen; et al. (2026). **GapForge: Directed Compiler Fuzzing via Coverage-Gap Analysis**. arXiv:2607.15762. [Primary source](https://arxiv.org/abs/2607.15762). Direct; abstract examination.

### C143

Yue Shui; Chenyu Ma; Hangfei Xu; et al. (2026). **Harness Engineering for LLM-Driven GPU Kernel Generation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2607.17979). Direct; abstract examination.

### C144

Vishnu Asutosh Dasu; Monika Santra; Md Rafi Ur Rashid; et al. (2026). **Heimdall: Formally Verified Automated Migration of Legacy eBPF Programs to Rust**. arXiv preprint. [Primary source](https://arxiv.org/abs/2605.25411). Direct; abstract examination.

### C145

Hanyun Jiang; Peisen Yao; Kaiyue Li; et al. (2026). **HintPilot: LLM-based Compiler Hint Synthesis for Code Optimization**. Findings of ACL 2026. [Primary source](https://aclanthology.org/2026.findings-acl.1251/). Direct; full-text examination.

### C146

Shengbo Wang; Mingwei Liu; Guangsheng Ou; et al. (2026). **His2Trans: A Knowledge-Guided Agentic Framework for Project-Level C-to-Rust Migration**. arXiv preprint. [Primary source](https://arxiv.org/abs/2603.02617). Direct; abstract examination.

### C147

Gaurav Agarwal; Ashish Garg; Isha Singhal (2026). **How Much of a Real Workload Can LLM-Generated GPU Kernels Actually Reach?**. arXiv preprint. [Primary source](https://arxiv.org/abs/2609.21058). Enabling; full-text examination.

### C148

Annabelle Sujun Tang; Wei Tang; Songyao Jiang; et al. (2026). **How to Train Your Little Dragon: Teaching a Small Language Model to Construct and Refine GPU Optimization Scripts**. arXiv preprint. [Primary source](https://arxiv.org/abs/2610.20980). Direct; abstract examination.

### C149

Williams, Evan; Lubin, Justin; Lacouture, Rubens; et al. (2026). **Interactive Compiler Scheduling by Navigation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2611.35064). Direct; abstract examination.

### C150

Bodhisatwa Chatterjee; Mohamed Tarek Ibn Zaid; Sana Damani; et al. (2026). **KernelArmor: End-to-End Agentic System for Establishing Memory and Thread Safety for CUDA**. arXiv:2611.18754. [Primary source](https://arxiv.org/html/2611.18754v1). Direct; full-text examination.

### C151

Kris Shengjun Dong; Sahil Modi; Dima Nikiforov; et al. (2026). **KernelBlaster: Continual Cross-Task CUDA Optimization via Memory-Augmented In-Context Reinforcement Learning**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.14293). Direct; abstract examination.

### C152

Peiyu Zang; Jian Tao; Jialing Zhang; et al. (2026). **KernelGenBench: Can LLMs and Agents Write Efficient Kernels Across Operator Sources and Hardware Platforms?**. arXiv preprint. [Primary source](https://arxiv.org/abs/2607.27231). Enabling; abstract examination.

### C153

Taras Sereda; Burak Bartan; Ankita Nayak; et al. (2026). **KForge: LLM-Driven Cross-Platform Kernel Generation for AI Accelerators**. ISCA 2026 MLArchSys workshop. [Primary source](https://arxiv.org/abs/2606.02963). Direct; abstract examination.

### C154

Shiyi Cao; Ziming Mao; Joseph E. Gonzalez; Ion Stoica (2026). **K-Search: LLM Kernel Generation via Co-Evolving Intrinsic World Model**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.19128). Direct; abstract examination.

### C155

Guido Martínez; Bastian Köpcke; Jonáš Fiala; et al. (2026). **Kuiper: Correct and Efficient GPU Programming with Dependent Types and Separation Logic**. Proceedings of the ACM on Programming Languages10, PLDI, article202. [Primary source](https://mtzguido.github.io/pubs/kuiper-pldi26.pdf). Context; full-text examination.

### C156

Zixi Zhang; Jiayi Nie; Haoran Wu; et al. (2026). **LARK: Lean-Assisted Reasoning for LLM-Generated GPU Kernels**. arXiv:2611.02028. [Primary source](https://arxiv.org/abs/2611.02028). Direct; abstract examination.

### C157

Zahra Moti; Heydar Soudani; Jonck van der Kogel (2026). **LegacyTranslate: LLM-based Multi-Agent Method for Legacy Code Translation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2603.14054). Direct; abstract examination.

### C158

Zhang, Shuoming; Zhao, Jiacheng; Xia, Chunwei; et al. (2026). **LEGO-Compiler: Enhancing Neural Compilation Through Translation Composability**. CCF Transactions on High Performance Computing, 2026; arXiv v1 consulted. [Primary source](https://arxiv.org/abs/2505.20356). Direct; full-text examination.

### C159

Sarah Bedell; Nazanin Siavash; Armin Moin (2026). **LLM4C2Rust: Large Language Models for Automated Memory-Safe Code Transpilation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2604.15485). Direct; abstract examination.

### C160

Max Ramstad; Nicolas Bohm Agostini; Antonino Tumeo (2026). **LLM-Driven Optimization for High-Level Synthesis**. Computing Frontiers 2026, pp.323–326. [Primary source](https://doi.org/10.1145/3801487.3806068). Direct; abstract examination.

### C161

Xiangxin Fang; Jiaqin Kang; Rodrigo Rocha; et al. (2026). **LLM-VeriOpt: Verification-Guided Reinforcement Learning for LLM-Based Compiler Optimization**. CGO 2026. [Primary source](https://samainsworth.github.io/LLM-VeriOpt-CGO2026.pdf). Direct; full-text examination.

### C162

Zhao Tian; Yingquan Zhao; Chenyao Suo; et al. (2026). **LLVM-Bench: Benchmarking and Advancing Large Language Models for LLVM Compiler Issue Resolution**. arXiv:2607.00700. [Primary source](https://arxiv.org/abs/2607.00700). Enabling; abstract examination.

### C163

Chunhao Liao; Hongxu Xu; Xintong Zhou; et al. (2026). **LLVM Translation Validation Automated with Large Language Models and Lean**. arXiv:2609.19583. [Primary source](https://cs.uwaterloo.ca/~cnsun/public/preprint/trivet/trivet.pdf). Direct; full-text examination.

### C164

Renze Lin; Ran Wang; Guanghuan Hu; Xianghua Xu (2026). **LMFuzz: Program repair fuzzing based on large language models**. Automated Software Engineering33 Article25; online2025. [Primary source](https://link.springer.com/article/10.1007/s10515-025-00568-8). Direct; abstract examination.

### C165

Zoe Paraskevopoulou (2026). **Machine-Generated, Machine-Checked Proofs for a Verified Compiler (Experience Report)**. PACMPL 10, ICFP, Article302. [Primary source](https://arxiv.org/html/2602.20082v1). Direct; full-text examination.

### C166

Hongzheng Chen; Alexander Novikov; Ngân Vũ; et al. (2026). **Magellan: Autonomous Discovery of Novel Compiler Optimization Heuristics with AlphaEvolve**. arXiv:2601.21096; LLVM Developers' Meeting2025 talk. [Primary source](https://arxiv.org/html/2601.21096v1). Direct; full-text examination.

### C167

Tang, Annabelle Sujun; Priebe, Christopher; Qin, Lianhui; Esmaeilzadeh, Hadi (2026). **MOSAIC: More LLMs, Less Cost through Collaborative Reasoning for Compiler Optimizations**. arXiv preprint. [Primary source](https://arxiv.org/abs/2602.01935). Direct; abstract examination.

### C168

Qingchao Shen; Zan Wang; Haoyang Ma; et al. (2026). **Optimization-Aware Test Generation for Deep Learning Compilers**. ICSE2026. [Primary source](https://doi.org/10.1145/3744916.3773216). Adjacent; full-text examination.

### C169

Yiqun Liu; Yingsheng Wu; Ruqi Yang; et al. (2026). **PassNet: Scaling Large Language Models for Graph Compiler Pass Generation**. arXiv preprint. [Primary source](https://arxiv.org/abs/2605.29357). Direct; abstract examination.

### C170

Lu, Wesley; Liu, Runzhou; Du, Hongru; Yi, Xinyao (2026). **Pattern-Driven Evaluation of LLM Code Optimization: Isolating Compiler-Transcendent Semantic Reasoning**. arXiv preprint. [Primary source](https://arxiv.org/abs/2610.24835). Adjacent; abstract examination.

### C171

Yang Li; Minghui Li; Liming Fang (2026). **PRLBridge: A Legality-Aware Interface between Compilers and LLMs for Secure DNN Obfuscation**. ACM Transactions on Software Engineering and Methodology 35(11), article 355. [Primary source](https://doi.org/10.1145/3817605). Direct; abstract examination.

### C172

Zhiqiang Yuan; Wenjun Mao; Zhuo Chen; et al. (2026). **Project-Level C-to-Rust Translation via Pointer Knowledge Graphs**. FSE 2026. [Primary source](https://arxiv.org/abs/2510.10956). Direct; abstract examination.

### C173

Bodhisatwa Chatterjee; Drew Zagieboylo; Sana Damani; et al. (2026). **ProofWright: Towards Agentic Formal Verification of CUDA**. arXiv:2511.12294v2 (initial 2025; revised 2026). [Primary source](https://arxiv.org/html/2511.12294v2). Direct; full-text examination.

### C174

Archibald Browne; Eugene Lee; Cristopher Salvi (2026). **Proving LLM-Generated GPU Kernels Correct and Safe: Floating-Point Verification in Lean and VerCors**. arXiv:2610.24548. [Primary source](https://arxiv.org/html/2610.24548v1). Direct; full-text examination.

### C175

Genghan Zhang; Yixin Dong; Chengze Fan; et al. (2026). **PTXBench: Benchmarking and Adapting LLMs for GPU Kernel Optimization with Architecture-specific PTX**. arXiv preprint. [Primary source](https://arxiv.org/abs/2608.17379). Direct; abstract examination.

### C176

Martin C. Rinard (2026). **Quantitative Comparison of Credible Compilation and Verification In Coding Agent Compiler Development**. arXiv:2605.08927. [Primary source](https://arxiv.org/abs/2605.08927). Direct; abstract examination.

### C177

Jinjun Huang; Zhongzhen Wen; Tongtong Xu; et al. (2026). **RealisticTritonBench: A Benchmark for Triton-Kernel Generation in Real-World AI Frameworks**. ASE 2026. [Primary source](https://arxiv.org/abs/2608.12004). Enabling; abstract examination.

### C178

Yanli Wang; Yanlin Wang; Suiquan Wang; et al. (2026). **RepoTransBench: A Real-World Multilingual Benchmark for Repository-Level Code Translation**. IEEE Transactions on Software Engineering 52(2):675–690. [Primary source](https://arxiv.org/abs/2412.17744). Enabling; abstract examination.

### C179

Ashkan Vedadi Gargary; Guido Martínez; Sebastian Burckhardt; et al. (2026). **RESOLVE: Language-Agnostic Validation of GPU Kernels Through Testing, Reduction, and Proof**. arXiv preprint. [Primary source](https://arxiv.org/abs/2610.05683). Direct; full-text examination.

### C180

Muhammad Hassnain (2026). **Re-Testing LLM-Based C-to-Rust Translations Against Their Original C**. arXiv preprint. [Primary source](https://arxiv.org/abs/2611.23839). Enabling; full-text examination.

### C181

Donghui Li; Yingying Li; Bo Zhao; et al. (2026). **RL–LLMfuzzer: reinforcement learning–guided dual–model differential fuzzing for compiler testing**. Journal of King Saud University Computer and Information Sciences38 Article656. [Primary source](https://link.springer.com/article/10.1007/s44443-026-01115-5). Direct; full-text examination.

### C182

Tianyang Zhou; Ziyi Zhang; Haowen Lin; et al. (2026). **SACTOR: LLM-Driven Correct and Idiomatic C to Rust Translation with Static Analysis and FFI-Based Verification**. ACL 2026. [Primary source](https://arxiv.org/abs/2503.12511). Direct; abstract examination.

### C183

Muhammad Farrukh; Baris Coskun; Tapti Palit; Michalis Polychronakis (2026). **SafeTrans: LLM-assisted Transpilation from C to Rust**. ReCode 2026 workshop. [Primary source](https://arxiv.org/abs/2505.10708). Direct; abstract examination.

### C184

Edward Lin; Sahil Modi; Siva Kumar Sastry Hari; et al. (2026). **SOL-ExecBench: Speed-of-Light Benchmarking for Real-World GPU Kernels Against Hardware Limits**. arXiv preprint. [Primary source](https://arxiv.org/abs/2603.19173). Enabling; abstract examination.

### C185

Shiyang Li; Guangyan Sun; Jinwei Tang; et al. (2026). **SparseDitto: An Agentic Sparse Compilation Framework through Architecture-Aware Synthesis on GPUs**. arXiv preprint. [Primary source](https://arxiv.org/abs/2608.05033). Direct; abstract examination.

### C186

Haocheng Xu; Ye Qiao; Phyo Pyae Moe Aung; et al. (2026). **Structure-augmented LLMs for High-Level Synthesis Pragma Optimization**. MLCAD 2026. [Primary source](https://arxiv.org/abs/2609.38601). Direct; abstract examination.

### C187

Martin C. Rinard (2026). **Testing, Credible Compilation, and Verification in the Axon Verified Compiler in Lean and Claude Code**. PAgE 2026. [Primary source](https://arxiv.org/html/2605.01660v3). Direct; full-text examination.

### C188

Dipankar Sarkar (2026). **The Correctness Illusion in LLM-Generated GPU Kernels**. arXiv preprint. [Primary source](https://arxiv.org/abs/2606.20128). Enabling; abstract examination.

### C189

Shuoming Zhang; Jiacheng Zhao; Qiuchu Yu; et al. (2026). **The New Compiler Stack: A Survey on the Synergy of LLMs and Compilers**. CCF Transactions on High Performance Computing 8(2):148-179. [Primary source](https://arxiv.org/html/2601.02045v1). Context; full-text examination.

### C190

Guido Martínez; Tyler Sorensen (2026). **The Next Frontier for AI-Generated Kernels: Correctness**. PAgE2026, pp25–37. [Primary source](https://mtzguido.github.io/pubs/kuiperbench.pdf). Direct; full-text examination.

### C191

Fazel, Zahra; Gamage, Sunanda; Bagi, Shayan Shirahmad Gale; et al. (2026). **T-LLM Compiler: Trusted LLM-based Code Optimization and Verification Framework**. arXiv preprint. [Primary source](https://arxiv.org/abs/2608.14953). Direct; abstract examination.

### C192

Yang Yu; Peiyu Zang; Chi Hsu Tsai; et al. (2026). **Towards Automated Kernel Generation in the Era of LLMs**. IJCAI 2026 survey track. [Primary source](https://arxiv.org/abs/2601.15727). Context; abstract examination.

### C193

Feng Luo; Jiachen Liu; Cuiyun Gao; et al. (2026). **Towards Reliable C-to-Rust Translation with Rule-Guided Reasoning and Reinforcement Learning**. ASE 2026 Industry Showcase. [Primary source](https://arxiv.org/abs/2607.19966). Direct; abstract examination.

### C194

Zhiqiang Yuan; Weitong Chen; Hanlin Wang; et al. (2026). **TransAgent: Enhancing LLM-Based Code Translation via Fine-Grained Execution Alignment**. FSE 2026. [Primary source](https://arxiv.org/abs/2409.19894). Direct; abstract examination.

### C195

Wonseok Oh; Hakjoo Oh (2026). **TypeCare: Boosting Python Type Inference Models via Context-Aware Re-Ranking and Augmentation**. ICSE2026. [Primary source](https://prl.korea.ac.kr/papers/icse26typecare.pdf). Enabling; full-text examination.

### C196

Zheng, Zhongchun; Wu, Kan; Cheng, Long; et al. (2026). **VecTrans: Enhancing Compiler Auto-Vectorization through LLM-Assisted Code Transformations**. CCF Transactions on High Performance Computing, 2026; arXiv version consulted. [Primary source](https://arxiv.org/abs/2503.19449). Direct; abstract examination.

### C197

Singh, Dev Pratap; Feng, Rong; Saha, Suman (2026). **Verified Learning for Compiler Optimization: An LLM-Guided Architecture with Formal Control**. arXiv preprint. [Primary source](https://arxiv.org/abs/2609.27214). Direct; full-text examination.

