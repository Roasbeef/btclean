import BtcLean.Impl.ISA.RV64.Chain.Step.NodeStep
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call of a function of the node in Core on x86-64

  The facts about the node come from the RV64 proofs. They look at one register only, the stack
  pointer of RV64.

  Checked claims:
  * `callStack_top`: the stack of the callee is the same range for both machines.
  * `CallReady.owned`: the ranges of the node and the ranges `E` are in use.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The part of the stack that such a function may use has `s` bytes. The return address is in
it. -/
abbrev callStack (s : Nat) (r : Nat → Word) : Word × Nat :=
  (r 4 + 8#64 - BitVec.ofNat 64 s, s)

/-- Registers of RV64 with a stack pointer above the return address. -/
def stackTop (r : Nat → Word) : Nat → Word := fun _ => r 4 + 8#64

/-- The stack below this stack pointer is the stack of the function. -/
theorem callStack_top (s : Nat) (r : Nat → Word) :
    RV64.Chain.callStack s (stackTop r) = callStack s r := rfl

/-- The program calls a function with the registers `r` and the memory `m`. The code in memory is
that of the memory `m0`. The function may use the ranges of the node, its stack and the further
ranges `E`. It may cost `c` units of the room, and it may use `s` bytes of the stack. -/
structure CallReady (p : Permissions) (H : Heap (UserData p)) (W : NodeRest H) (K : ChainPlace)
    (m0 : Memory) (c s : Nat) (i : Stage) (V : ChainView) (R E : List (Word × Nat)) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- Only writable bytes have changed. -/
  later : Later (user p) m0 m
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The function may read it. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 + 8#64 - BitVec.ofNat 64 s, s - 8)
  /-- The node. -/
  node : FullNode (user p) H W K i V R (callStack s r) m
  /-- The further ranges are in use. They are apart from the node and the stack. -/
  extra : ∀ q ∈ E, H.Owned m q.1 q.2 ∧ ∀ t ∈ callStack s r :: nodeParts K V R, Apart t q
  /-- The room. -/
  room : ∃ k, H.room m (k + c)

/-- The function at `pc` does its work and returns. -/
abbrev Performs (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (c s : Nat) (V : ChainView) (R E : List (Word × Nat)) (pc : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (out : NodeClaim) : Prop :=
  Leads p lib ⟨pc, r, f, m, fs⟩ (Handed H ⟨pc, r, f, m, fs⟩
    (callStack s r :: (E ++ nodeParts K V R)) fun q heap => ∃ i' V' R' E',
      NodeStep (user p) H W K c s V R E (stackTop r) m out q heap i' V' R' E')

variable {p : Permissions} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {m0 m : Memory} {c s : Nat} {i : Stage} {V : ChainView} {R E : List (Word × Nat)}
  {r : Nat → Word}

/-- All ranges of the function are in use. -/
theorem CallReady.owned (h : CallReady p H W K m0 c s i V R E r m) :
    ∀ q ∈ callStack s r :: (E ++ nodeParts K V R), H.Owned m q.1 q.2 := by
  have own := h.node.owned
  refine List.forall_mem_cons.mpr ⟨own _ (.head _), List.forall_mem_append.mpr
    ⟨fun q mem => (h.extra q mem).1, fun q mem => own q (.tail _ mem)⟩⟩

end BtcLean.Impl.ISA.X86.Chain
