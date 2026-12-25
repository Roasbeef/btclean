import BtcLean.Impl.ISA.X86.MultisigLoaded

/-!
  # The walk of btcd's opcodeCheckMultiSig saves a pair on x86-64

  With a signature that is not empty the opcode writes the slices of the pair
  and the hash type to its frame. Then it asks if an earlier pass has parsed
  the signature.

  Checked claims:
  * From the loaded pair every run reaches the parser, the check of the key or
    the way back to the head of the walk, as the marks in the record say.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The words of the frame during a pass over a signature that is not empty. -/
abbrev holdWords (c : Call) (t : Taken) (i j : Nat) (key sig : Item) (kind : BitVec 32) :
    Segwit.Fields :=
  (136, 8, word (sig.bytes.length - 1)) :: (68, 4, kind.zeroExtend 64) ::
    (160, 8, word sig.cap) :: (312, 8, sig.ptr) :: (200, 8, word key.cap) :: (328, 8, key.ptr) ::
      (192, 8, word key.bytes.length) :: passWords c t i j

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g rec : Word}
  {depth : Nat} {c : Call} {cur : Cursor} {index i j cost : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {t : Taken} {key sig : Item} {s : State}
  {kind : BitVec 32} {w : Nat → Word}

private theorem byte_zero {b : BitVec 8} :
    (b.zeroExtend 64 <<< 56 == BitVec.zeroExtend 64 (0 : BitVec 8) <<< 56) = true ↔
      b.zeroExtend 64 = (0 : Word) := by
  rw [beq_iff_eq]
  bv_decide

/-- The opcode saves the pair and reads the marks of the record. -/
theorem holdPair (h : Kept p H layout sp g depth I start s.mem (passWords c t i j ++ buffers w) 0
      s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 2377) sp g s) (r2 : s.regs 2 = rec) (r9 : s.regs 9 = word sig.bytes.length)
    (r10 : s.regs 10 = key.ptr) (r0 : s.regs 0 = word key.bytes.length)
    (r6 : s.regs 6 = word key.cap) (record : Source p H ⟨sp, depth, layout.top⟩ s.mem rec 32)
    (slice : SliceAt s.mem rec sig.ptr (word sig.bytes.length) (word sig.cap))
    (bytes : Source p H ⟨sp, depth, layout.top⟩ s.mem sig.ptr sig.bytes.length)
    (some' : sig.bytes.length ≠ 0)
    (last : (s.mem (sig.ptr + word (sig.bytes.length - 1))).zeroExtend 64 = kind.zeroExtend 64) :
    CheckedArrives p s fun u =>
      (Runs (if readLE s.mem (rec + 25) 1 = 0 then here + 2469 else
          if readLE s.mem (rec + 24) 1 = 0 then here + 2217 else here + 2893) sp g u ∧
        (∀ k ∈ [1, 3, 7, 8, 11, 12, 13, 15], u.regs k = s.regs k) ∧ u.regs 2 = rec ∧
        u.regs 9 = word (sig.bytes.length - 1) ∧ u.regs 6 = word sig.cap ∧
        u.regs 10 = key.ptr) ∧
      Kept p H layout sp g depth I start s.mem (holdWords c t i j key sig kind ++ buffers w) 0
        u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨one, two, three⟩ := slice
  have pred : word sig.bytes.length - 1 = word (sig.bytes.length - 1) := by
    rw [show sig.bytes.length = sig.bytes.length - 1 + 1 by omega, ← word_succ,
      BitVec.add_sub_cancel]
    rfl
  have read (off k : Nat) (fits : off + k ≤ 32) := user.read (record.1.field off k fits)
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code h text 192 8 (word key.bytes.length) rfl
  go_step text run [r10]
  go_put user code h text 328 8 key.ptr rfl
  go_step text run [r6]
  go_put user code h text 200 8 (word key.cap) rfl
  have v0 := (h.load record 0 8 (by decide)).trans one
  rw [show rec + BitVec.ofNat 64 0 = rec from BitVec.add_zero _] at v0
  go_step text run [r2, v0]
  refine ⟨by simpa using read 0 8 (by decide), ?_⟩
  go_put user code h text 312 8 sig.ptr rfl
  have v2 : readLE _ (rec + 16) 8 = word sig.cap := (h.load record 16 8 (by decide)).trans three
  go_step text run [r2, v2]
  refine ⟨read 16 8 (by decide), ?_⟩
  go_put user code h text 160 8 (word sig.cap) rfl
  have place : word sig.bytes.length + (sig.ptr + -1) = sig.ptr + word (sig.bytes.length - 1) := by
    rw [← pred]
    ring
  have hash {l : Segwit.Fields} {m : Memory}
      (h : Kept p H layout sp g depth I start s.mem l 0 m) :
      readLE m (word sig.bytes.length + (sig.ptr + -1)) 1 = kind.zeroExtend 64 := by
    rw [place, BtcLean.Impl.Btcd.RiscV.readByte, h.byte (x := sig.ptr + word (sig.bytes.length - 1))
      ⟨bytes.1.2 _ (by omega), bytes.2.1.2 _ (by omega), bytes.2.2.2 _ (by omega)⟩, last]
  go_step text run [r9]
  rw [hash h]
  refine ⟨by
    rw [place]
    exact user.read (bytes.1.field (sig.bytes.length - 1) 1 (by omega)), ?_⟩
  go_half user code h text 68 kind
  go_step text run [r9, pred]
  go_put user code h text 136 8 (word (sig.bytes.length - 1)) rfl
  have v25 : readLE _ (rec + 25) 1 = readLE s.mem (rec + 25) 1 := h.load record 25 1 (by decide)
  have v24 : readLE _ (rec + 24) 1 = readLE s.mem (rec + 24) 1 := h.load record 24 1 (by decide)
  go_step text run [r2, v25]
  refine ⟨read 25 1 (by decide), ?_⟩
  go_forget h (holdWords c t i j key sig kind ++ buffers w)
  obtain ⟨b, eq⟩ : ∃ b : BitVec 8, readLE s.mem (rec + 25) 1 = b.zeroExtend 64 :=
    ⟨_, BtcLean.Impl.Btcd.RiscV.readByte ..⟩
  obtain ⟨d, eq'⟩ : ∃ b : BitVec 8, readLE s.mem (rec + 24) 1 = b.zeroExtend 64 :=
    ⟨_, BtcLean.Impl.Btcd.RiscV.readByte ..⟩
  rw [eq] at v25 ⊢
  rw [eq'] at v24 ⊢
  by_cases zero : b.zeroExtend 64 = (0 : Word)
  · rw [ite_eq_left (byte_zero.mpr zero), ite_eq_left zero]
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread,
      run.low, run.high⟩, by simp [put], r2, by simp [put], by simp [put], r10⟩, h⟩
  rw [ite_eq_right (mt byte_zero.mp zero), ite_eq_right zero]
  go_step text run [r2, v24]
  refine ⟨read 24 1 (by decide), ?_⟩
  by_cases bad : d.zeroExtend 64 = (0 : Word)
  · rw [ite_eq_left (byte_zero.mpr bad), ite_eq_left bad]
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread,
      run.low, run.high⟩, by simp [put], r2, by simp [put], by simp [put], r10⟩, h⟩
  rw [ite_eq_right (mt byte_zero.mp bad), ite_eq_right bad]
  go_step text run [r2]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, by simp [put], r2, by simp [put], by simp [put], r10⟩, h⟩

end BtcLean.Impl.ISA.X86.Multisig
