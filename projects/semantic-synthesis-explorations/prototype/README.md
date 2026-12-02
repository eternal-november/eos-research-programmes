undefined
## A synthesized controller used as an operation

[Run `node check-operation.mjs`](check-operation.mjs) to call the installed SQLite reservation controller from a separate, synthesized dispatch program. The [exporter](operation.mjs) checks the controller, copies its image, and represents each admitted call by its joint successor and an observable return count. It does not choose a new controller at the call site. This fragment covers finite support interpretations, exact declared scalar entry states, serial execution, and no pending events on entry or exit.

The caller observes how many primitive commands actually ran, not whether an unobserved commit took effect. With the authored modeled deadline and priority restriction, normal and commit-before-reply calls take the ordinary route; the rollback-and-retry call takes the priority route. Collapsing the return to a bare success event leaves this caller without a valid policy in the same finite model. The native check runs the copied inner image against SQLite, reads the durable reservation, and checks the caller's queue file. The durations are logical command costs, not measured time or production guarantees.
