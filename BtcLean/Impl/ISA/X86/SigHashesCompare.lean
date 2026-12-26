import BtcLean.Impl.ISA.X86.ExecuteSmallEqual
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.SigHashesFill

/-!
  # The comparison of a hash with zero in newTxSigHashes on x86-64

  newTxSigHashes calls memequal to compare the transaction identifier of an
  outpoint with 32 zero bytes. Both lie in its frame.

  Checked claims:
  * memequal keeps the frame.
  * If it reports equal bytes, the four words of the hash are zero.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

variable {p : Permissions} {H : GoHeap} {sp g o : Word} {depth cost : Nat} {I : Word → Prop}
  {start : Memory} {s : State}

/-- Equal bytes make equal words. -/
theorem sameWord {m q : Memory} {a b : Word} {n : Nat}
    (same : ∀ i, i < n → m (a + BitVec.ofNat 64 i) = q (b + BitVec.ofNat 64 i)) :
    readLE m a n = readLE q b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, ih fun i lt => same i (by omega), same n (by omega)]

/-- The linked comparison routine and its body. -/
structure Compares (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- The entry. -/
  entry : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual)
  /-- The body. -/
  body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody)

/-- The comparison tells whether the hash is zero. -/
theorem scanEqual (user : Canonical p) (code : Compares p I start) {l : Fields} {w : Nat → Word}
    (h : Filling p H sp g depth I start o (Calls btcdAMD64MemEqualBase (SigHashes.body + 270) sp g)
      (quad 164 w ++ ([(98, 8, 0), (106, 8, 0), (114, 8, 0), (122, 8, 0)] ++ l)) [] cost s)
    (deep : 8 ≤ depth)
    (r0 : s.regs 0 = sp + word 164) (r3 : s.regs 3 = sp + word 98) (r1 : s.regs 1 = 32) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (SigHashes.body + 270) sp g)
        ([(98, 8, 0), (106, 8, 0), (114, 8, 0), (122, 8, 0)] ++ l) [] cost u ∧
        ((u.regs 0).truncate 8 ≠ (0 : BitVec 8) → ∀ i, i < 4 → w i = 0) := by
  have frame := h.seat.locals.frame
  have run := h.run.run
  have entry := code.entry.now frame
  have body := code.body.now frame
  have view (off : Nat) (fits : off + 32 ≤ 320) : UserSpan p.readable (sp + word off) 32 :=
    user.read (frame.held.high frame.held.read (by change _ ≤ 320; exact fits))
  have start := Execute.smallMemEqual (p := p) (m := s.mem) (r := s.regs) (f := s.flags)
    (fs := s.fsBase) (n := 32) entry code.entry.1 body code.body.1
    (by simp only [word]; bv_decide) r0 r3 r1 (by decide) (by decide)
    (fun small => absurd small (by decide)) (view 164 (by decide)) (view 98 (by decide))
    (by
      rw [run.stack]
      exact user.read (frame.held.low (k := 8) (n := 8) frame.held.read deep
        (by dsimp only; omega)))
    (by
      rw [run.stack, h.run.link]
      exact h.run.canonical)
  refine from_pc run.pc ?_
  refine arrives_mono (Returns.arrives start) fun t ret => ?_
  obtain ⟨pc, stack, bp, thread, _, low, high, heap, equal, cases_⟩ := ret
  rw [run.stack, h.run.link] at pc
  rw [run.stack, BitVec.sub_add_cancel] at stack
  have seat := h.seat
  refine ⟨⟨⟨pc, stack, thread.trans run.thread, low.trans run.low, high.trans run.high⟩, by
    rw [heap]
    exact seat.forget (by simp +contextual) (by simp)⟩, fun some i small => ?_⟩
  have all := equal.mp (cases_.resolve_left some)
  have left := quad_words (o := 164) (fun f mem => seat.locals.holds f
    (List.mem_append_left _ mem)) i small
  have right := quad_words (o := 98) (w := fun _ => 0) (fun f mem => seat.locals.holds f
    (List.mem_append_right _ (List.mem_append_left _ mem))) i small
  rw [← left, ← right]
  exact sameWord fun j lt => by
    rw [BitVec.add_assoc, BitVec.add_assoc (sp + word 98), word, word, ← BitVec.ofNat_add]
    exact all (8 * i + j) (by omega)

end BtcLean.Impl.ISA.X86.SigHashes
