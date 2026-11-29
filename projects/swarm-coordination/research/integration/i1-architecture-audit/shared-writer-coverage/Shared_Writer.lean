import Mathlib
namespace I1Writer
universe u v w
structure Settlement (Key : Type u) (Payload : Type v) (Peer : Type w) where
  topic : Key
  oldBody : Option Payload
  grant : Set Peer
  credited : Prop

structure Attempt (Key : Type u) (Payload : Type v) (Peer : Type w) where
  topic : Key
  body : Payload
  peer : Peer
  exactHistory : Prop

variable {Key : Type u} {Payload : Type v} {Peer : Type w}

def valid (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer) : Prop :=
  r.exactHistory ∧ r.topic = q.topic ∧ q.oldBody = some r.body ∧ r.peer ∈ q.grant

def write (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer) :
    Settlement Key Payload Peer :=
  {q with credited := q.credited ∨ valid q r}

def transfer (q : Settlement Key Payload Peer) (live : Set Peer) :
    Settlement Key Payload Peer :=
  {q with grant := live}

theorem original_immutable (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer) :
    (write q r).oldBody = q.oldBody := rfl

theorem positive_for_all
    (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer) (live : Set Peer)
    (kind : r.exactHistory) (topic : r.topic = q.topic)
    (retained : q.oldBody = some r.body) (fence : r.peer ∈ live) :
    (write (transfer q live) r).credited := by
  exact Or.inr ⟨kind,topic,retained,fence⟩

theorem not_recreated (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer)
    (prior : ¬ q.credited) (final : (write q r).credited) :
    q.oldBody = some r.body := by
  rcases final with old | been
  · exact False.elim (prior old)
  · exact been.2.2.1

theorem stale_never_spends_credit
    (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer)
    (live : Set Peer) (out : r.peer ∉ live) :
    (write (transfer q live) r).credited ↔ q.credited := by
  constructor
  · rintro (prev|attempt)
    · exact prev
    · exact False.elim (out attempt.2.2.2)
  · exact Or.inl

theorem repeat_transition (q : Settlement Key Payload Peer) (r : Attempt Key Payload Peer) :
    (write (write q r) r).credited ↔ (write q r).credited := by
  change (q.credited ∨ valid q r) ∨ valid q r ↔ q.credited ∨ valid q r
  simp

end I1Writer
