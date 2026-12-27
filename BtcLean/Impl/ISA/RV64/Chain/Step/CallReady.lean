import BtcLean.Impl.ISA.RV64.Chain.Step.FullNode

/-!
  # A call of a function of the node in Core on RV64

  Checked claims:
  * `CallReady.owned`: the ranges of the node and the ranges `E` are in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The part of the stack that such a function may use has 1 MiB. -/
abbrev callStack (r : Nat → Word) : Word × Nat := (r 2 - 1048576#64, 1048576)

/-- The program calls a function with the registers `r` and the memory `m`. The code in memory is
that of the memory `m0`. The function may use the ranges of the node, its stack and the further
ranges `E`. It may cost `c` units of the room. -/
structure CallReady (p : Permissions) (H : Heap (Data p)) (W : NodeRest H) (K : ChainPlace)
    (m0 : Memory) (c : Nat) (i : Stage) (V : ChainView) (R E : List (Word × Nat)) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- Only writable bytes have changed. -/
  later : Later p m0 m
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (callStack r)
  /-- The node. -/
  node : FullNode p H W K i V R (callStack r) m
  /-- The further ranges are in use. They are apart from the node and the stack. -/
  extra : ∀ q ∈ E, H.Owned m q.1 q.2 ∧ ∀ s ∈ callStack r :: nodeParts K V R, Apart s q
  /-- The room. -/
  room : ∃ k, H.room m (k + c)

variable {p : Permissions} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace} {m0 m : Memory}
  {c : Nat} {i : Stage} {V : ChainView} {R E : List (Word × Nat)} {r : Nat → Word}

/-- All ranges of the function are in use. -/
theorem CallReady.owned (h : CallReady p H W K m0 c i V R E r m) :
    ∀ q ∈ callStack r :: (E ++ nodeParts K V R), H.Owned m q.1 q.2 := by
  have own := h.node.owned
  refine List.forall_mem_cons.mpr ⟨own _ (.head _), List.forall_mem_append.mpr
    ⟨fun q mem => (h.extra q mem).1, fun q mem => own q (.tail _ mem)⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
