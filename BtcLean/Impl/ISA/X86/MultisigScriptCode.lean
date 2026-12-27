import BtcLean.Impl.ISA.X86.MultisigRemoving
import BtcLean.Impl.ISA.X86.MultisigWalked

/-!
  # The script code of btcd's opcodeCheckMultiSig on x86-64

  For a legacy script the opcode goes on with the loop that removes the
  signatures from the script code. For a version-zero witness program it goes on
  with the walk over the keys.

  Checked claims:
  * The opcode starts with the script after the last executed
    OP_CODESEPARATOR.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Mode)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (guarded_offset word word_sub)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp keys sigs : Word}
  {depth index n k cost fee hashFee checkFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {script : List UInt8} {start first : Memory} {s : State}
  {recs : List Word}

/-- The place where the opcode goes on with the script code. For a witness
program R11 holds the number of signatures. -/
def Onward (c : Call) (sp : Word) (u : State) : Prop :=
  match c.witness with
  | false => Runs (here + 1976) sp c.thread u ∧ u.regs 1 = word 0
  | true => Runs (here + 2139) sp c.thread u ∧ u.regs 11 = word c.sigs.length

/-- The opcode takes the script code from the engine. -/
theorem loadScript (h : Paused p H I sp depth c start first n k cost (poppedWords c keys sigs)
      s.mem)
    (env : Env p I c cur index flags script start C)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 1804) sp c.thread s) (at_ : s.regs 0 = c.vm) :
    CheckedArrives p s fun u => (Onward c sp u ∧ u.regs 0 = c.vm) ∧ u.regs 2 = cur.src ∧
      u.regs 10 = word (script.length - cur.sep) ∧ u.regs 9 = word (cur.cap - cur.sep) ∧
        u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have fits := env.fits
  have inside := fits.inside
  have cut := fits.cut
  have room := fits.room
  have f0 := env.load user h.frame (off := 128) (k := 8) (by decide)
  have f1 := env.load user h.frame (off := 136) (k := 8) (by decide)
  have f2 := env.load user h.frame (off := 152) (k := 8) (by decide)
  have f3 := env.load user h.frame (off := 168) (k := 8) (by decide)
  have f4 := env.load user h.frame (off := 392) (k := 8) (by decide)
  have w0 : readLE s.mem (c.vm + 128) 8 = cur.table := f0.2.trans env.scripts.1
  have w1 : readLE s.mem (c.vm + 136) 8 = word cur.count := f1.2.trans env.scripts.2
  have w2 : readLE s.mem (c.vm + 152) 8 = word cur.index := f2.2.trans env.place.1
  have w3 : readLE s.mem (c.vm + 168) 8 = word cur.sep := f3.2.trans env.place.2
  have f5 := env.load user h.frame (off := 384) (k := 8) (by decide)
  have w4 : readLE s.mem (c.vm + 392) 8 = readLE start (c.vm + 392) 8 := f4.2
  have w5 : readLE s.mem (c.vm + 384) 8 = readLE start (c.vm + 384) 8 := f5.2
  have mode := env.mode
  have src : ((-(word cur.cap - word cur.sep)).sshiftRight 63 &&& word cur.sep) + cur.text =
      cur.src := by
    rw [word_sub (cut.trans room.1), BitVec.and_comm, guarded_offset _ (by omega), Cursor.src]
    by_cases full : cur.sep = cur.cap
    · rw [ite_eq_left (by omega), ite_eq_left full]
      exact BitVec.zero_add _
    rw [ite_eq_right (by omega), ite_eq_right full]
    exact BitVec.add_comm _ _
  obtain ⟨span, one, two, three⟩ := env.record
  have row : (word cur.index + word cur.index <<< 1) <<< 3 = word cur.index * 24 := by
    generalize word cur.index = i
    bv_decide
  have step (k : Word) : cur.record + k = cur.table + (word cur.index * 24 + k) :=
    BitVec.add_assoc _ _ _
  have entry (off : Nat) (small : off + 8 ≤ 24) :
      UserSpan p.readable (cur.record + BitVec.ofNat 64 off) 8 ∧
        readLE s.mem (cur.record + BitVec.ofNat 64 off) 8 =
          readLE start (cur.record + BitVec.ofNat 64 off) 8 :=
    ⟨user.read ((span.mono fun _ h => h.1).field off 8 small),
      h.frame.read ((span.mono fun _ h => h.2).field off 8 small)⟩
  have e1 := entry 0 (by decide)
  rw [show cur.record + BitVec.ofNat 64 0 = cur.table + word cur.index * 24 from
    BitVec.add_zero _] at e1
  have e2 := entry 8 (by decide)
  have e3 := entry 16 (by decide)
  have g1 : readLE s.mem (cur.table + word cur.index * 24) 8 = cur.text := e1.2.trans one
  have g2 : readLE s.mem (cur.table + (word cur.index * 24 + 8)) 8 = word script.length :=
    step 8 ▸ e2.2.trans two
  have g3 : readLE s.mem (cur.table + (word cur.index * 24 + 16)) 8 = word cur.cap :=
    step 16 ▸ e3.2.trans three
  refine from_pc run.pc ?_
  go_step text run [at_, w1, w2]
  refine ⟨f1.1, f2.1, ?_⟩
  rw [ite_eq_right (above_words inside.1 inside.2)]
  go_step text run [at_, w0, w3, row, g1, g2, g3]
  refine ⟨f0.1, step 8 ▸ e2.1, f3.1, e1.1, step 16 ▸ e3.1, ?_⟩
  rw [ite_eq_right (not_above_words cut (by omega))]
  unfold Mode at mode
  unfold Onward
  cases kind : c.witness with
  | false =>
    rw [kind] at mode
    go_step text run [at_, w4, mode]
    refine ⟨f4.1, ?_⟩
    rw [ite_eq_left (by decide)]
    go_step text 1976 run []
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩, at_⟩, src, word_sub cut,
      word_sub (cut.trans room.1), rfl⟩
  | true =>
    rw [kind] at mode
    go_step text run [at_, w4]
    refine ⟨f4.1, ?_⟩
    rw [ite_eq_right (by simpa using mode.1)]
    go_step text run [at_, w5, mode.2]
    refine ⟨f5.1, ?_⟩
    rw [ite_eq_right (by decide)]
    go_step text 2139 run [known% h.begin 112 8 (word c.sigs.length)]
    exact ⟨h.begin.get user 112 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩, at_⟩, src, word_sub cut,
      word_sub (cut.trans room.1), rfl⟩

/-- The opcode computes the script code. -/
theorem Popped.load
    (at_ : Popped p H I sp depth c flags start first keys sigs cost recs s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) :
    CheckedArrives p s fun u => (Onward c sp u ∧ u.regs 0 = c.vm) ∧ u.regs 2 = cur.src ∧
      u.regs 10 = word (script.drop cur.sep).length ∧ u.regs 9 = word (cur.cap - cur.sep) ∧
        Walked p H I sp depth c flags start first
          ⟨keys, sigs, recs, cur.src, cur.cap - cur.sep, script.drop cur.sep⟩ cost
          (poppedWords c keys sigs) u.mem := by
  obtain ⟨run, self, paused, tables, young⟩ := at_
  refine arrives_mono (loadScript paused env needs.code needs.user run self)
    fun t ⟨on, t2, t10, t9, same⟩ => ?_
  have f := paused.frame
  have fits := env.fits
  have small := env.small
  have cut := fits.cut
  have cap := fits.room
  have rest : (script.drop cur.sep).length = script.length - cur.sep := List.length_drop
  refine ⟨on, t2, rest ▸ t10, t9, same ▸ ⟨paused, tables, ?_, young⟩⟩
  have slice : Span (fun x => p.readable x ∧ I x) cur.src (script.length - cur.sep) ∧
      Stored cur.src (script.drop cur.sep) s.mem := by
    unfold Cursor.src
    by_cases full : cur.sep = cur.cap
    · have none : script.length - cur.sep = 0 := by omega
      rw [ite_eq_left full]
      refine ⟨by rw [none]; exact ⟨cur.text.isLt.le, fun j no => absurd no (Nat.not_lt_zero _)⟩,
        fun j no => ?_⟩
      omega
    rw [ite_eq_right full]
    have inner := env.code.1.field cur.sep (script.length - cur.sep) (by omega)
    refine ⟨inner, fun j hj => ?_⟩
    rw [rest] at hj
    refine (f.same _ (inner.2 j hj).2).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (env.code.2 _ (by omega)).trans (by simp)
  refine ⟨rest ▸ seen_source f slice.1, slice.2, fun rec one => ?_, by dsimp only; omega,
    by dsimp only; omega⟩
  rw [rest]
  exact fun j hj => (tables.blocks rec one).own.apart _ (slice.1.2 j hj).2

end BtcLean.Impl.ISA.X86.Multisig
