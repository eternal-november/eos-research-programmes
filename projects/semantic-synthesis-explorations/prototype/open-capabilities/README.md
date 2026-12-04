# Separately synthesized open capabilities

A provider is synthesized once for **every client admitted by an open boundary**. Client compilation takes that boundary and its own specification, not provider source or code. Another certified provider for the same boundary can be freshly installed with the unchanged client. Live replacement and memory migration are not implemented.

[Semantic definitions, proofs, prior constructions and limits](Reusable_Open_Capabilities.tex) are the primary account. [Implementation](capability.mjs) uses the existing exact support-world interpreter and emits ordinary local-controller assembly code. [Conformance](check.mjs) checks cyclic-register families, repeated invocations, native interleaving and evidence mutations without a domain case study.

## Run

From the repository root:

```
node projects/semantic-synthesis-explorations/prototype/open-capabilities/check.mjs
```

The standalone [JSON entry point](cli.mjs) reads stdin and writes a JSON result. Its commands are `provider`, `certify-provider`, `check-provider`, `client`, `check-client`, `assembly-check`, and `run`. This is an independently callable prototype, not yet a new command in the top-level portable CLI.

`provider` accepts `{kind:"open-capability-source/v1", native, boundary}`. The native input is an existing `open-controller-assembly` world. The boundary contains a separate open assembly interpretation, the two addressed roles, a public service-phase partition and client menus, and a positive response bound in primitive cuts. Common named cells are retained by projection; native provider-private cells and messages remain private. All actual cuts must announce their scheduling row and service phase. This restriction is checked against delivered reports, not added by the compiler.

`client` accepts `{boundary, request:{invariant,accept}}`. Assertions use the existing specification forms. `check-provider` accepts `{source,provider}`; `check-client` accepts `{boundary,client}`. `assembly-check` and `run` accept `{source,provider,client}`; `run` additionally takes `trace:{initial,steps:[{kind,name,delivered}]}`. Runtime input contains actual addressed deliveries, not hidden world states. Original primitive laws and the unchanged native assembly checker remain the final gate.

## Meaning of the result

`provider-synthesized` supplies a uniform observation-based program and native closure evidence. `no-shared-provider` is exact only for the stated finite support laws, input menus, delivered cut profile and response bound. It does not mean a weaker interface, different observation system, or unbounded-response provider is impossible. There is no guessed provider-memory bound.

`client-not-realizable-in-boundary` concerns all behavior allowed by the interface. A particular provider may be more helpful. `provider-evidence-rejected` and `client-evidence-rejected` do not establish nonexistence; `capability-unresolved` includes unsupported profiles and exhausted analysis. Verification replays a proposed program and its closure, never reruns synthesis.

The progress obligation is not an assumption that a peer will eventually help. Every still-open invocation must return within the declared number of **all** primitive cuts, including client effects and uncontrollable events. A missing transition or an active deadlock is not successful return. Repeated invocations preserve private native state and the provider's controller memory.

Current executable scope is exact finite support, two roles, one announced turn or an uncontrollable-event turn, cutwise safety and finite response bounds. There are no dense-time, stochastic, reentrant-call, or arbitrary multi-client concurrent guarantees. The construction retains every primitive step and shared effect; it neither seals a call nor infers atomicity.
