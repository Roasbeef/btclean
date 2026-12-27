import BtcLean.Impl.ISA.X86.MultisigJudge

/-!
  # The signature check in btcd's opcodeCheckMultiSig on x86-64

  The walk builds the record of the base verifier in its frame and calls
  CheckSignature with it.

  Checked claims:
  * The record holds the slices of the key, of the signature without its hash
    type twice, the second time as the signature for the cache, and of the
    signature hash. CheckSignature gets the cache of the engine.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g : Word}
  {depth : Nat} {c : Call} {i j cost : Nat} {start first : Memory} {t : Taken}
  {key sig : Item} {s : State} {kind : BitVec 32} {w : Nat → Word} {sc : Word}

/-- The words of the record at the offset 400 of the frame. -/
abbrev recordWords (key sig : Item) (msgAt : Word) : Segwit.Fields :=
  [(400, 1, 0), (408, 8, key.ptr), (416, 8, word key.bytes.length), (424, 8, word key.cap),
    (432, 8, sig.ptr), (440, 8, word (sig.bytes.length - 1)), (448, 8, word sig.cap),
    (456, 8, sig.ptr), (464, 8, word (sig.bytes.length - 1)), (472, 8, word sig.cap),
    (480, 8, msgAt), (488, 8, 32), (496, 8, 32)]

/-- The walk clears the record. -/
theorem clearRecord (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 3217) sp g s) :
    CheckedArrives p s fun u => (Runs (here + 3259) sp g u ∧
        (∀ k ∈ [0, 1, 3], u.regs k = s.regs k) ∧ u.regs 2 = sp + word 400) ∧
      Kept p H layout sp g depth I start first
        ((400, 1, 0) :: (holdWords c t i j key sig kind ++ buffers w)) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user code h text run 400 408 [(400, 1)]
  go_wipe user code h text run 416 424 []
  go_wipe user code h text run 432 440 []
  go_wipe user code h text run 448 456 []
  go_wipe user code h text run 464 472 []
  go_wipe user code h text run 480 488 []
  go_wipe user code h text run 488 496 []
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, by simp [put], rfl⟩, h⟩

/-- The walk fills the record and calls CheckSignature. -/
theorem fillRecord (h : Kept p H layout sp g depth I start first
      ((400, 1, 0) :: (holdWords c t i j key sig kind ++ buffers w)) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 3259) sp g s) (len : s.regs 3 = 32)
    (room : s.regs 1 = 32) (at_ : s.regs 2 = sp + word 400)
    (cache : ∀ m l, Kept p H layout sp g depth I start first l cost m →
      UserSpan p.readable (c.vm + 88) 8 ∧ readLE m (c.vm + 88) 8 = sc) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        (recordWords key sig (s.regs 0) ++ (passWords c t i j ++ buffers w)) cost m ∧
      Enters btcdAMD64CheckSignatureBase (here + 3423) sp g m u ∧ u.regs 0 = sc ∧
      u.regs 3 = sp + word 400 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 192 8 (word key.bytes.length)]
  refine ⟨h.get user 192 8 (by decide), ?_⟩
  go_put user code h text 416 8 (word key.bytes.length) rfl
  go_step text run [known% h 200 8 (word key.cap)]
  refine ⟨h.get user 200 8 (by decide), ?_⟩
  go_put user code h text 424 8 (word key.cap) rfl
  go_step text run [known% h 328 8 key.ptr]
  refine ⟨h.get user 328 8 (by decide), ?_⟩
  go_put user code h text 408 8 key.ptr rfl
  go_step text run [known% h 136 8 (word (sig.bytes.length - 1))]
  refine ⟨h.get user 136 8 (by decide), ?_⟩
  go_put user code h text 440 8 (word (sig.bytes.length - 1)) rfl
  go_step text run [known% h 160 8 (word sig.cap)]
  refine ⟨h.get user 160 8 (by decide), ?_⟩
  go_put user code h text 448 8 (word sig.cap) rfl
  go_step text run [known% h 312 8 sig.ptr]
  refine ⟨h.get user 312 8 (by decide), ?_⟩
  go_put user code h text 432 8 sig.ptr rfl
  go_step text run []
  go_put user code h text 464 8 (word (sig.bytes.length - 1)) rfl
  go_step text run []
  go_put user code h text 472 8 (word sig.cap) rfl
  go_step text run []
  go_put user code h text 456 8 sig.ptr rfl
  go_step text run []
  go_put user code h text 488 8 32 len
  go_step text run []
  go_put user code h text 496 8 32 room
  go_step text run []
  go_put user code h text 480 8 (s.regs 0) rfl
  have none := cache _ _ h
  go_step text run [known% h 632 8 c.vm, none.2]
  go_forget h (recordWords key sig (s.regs 0) ++ (passWords c t i j ++ buffers w))
  exact ⟨h.get user 632 8 (by decide), none.1, h.below user deep, by dsimp only; decide, _, .refl,
    _, h, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, at_⟩

end BtcLean.Impl.ISA.X86.Multisig
