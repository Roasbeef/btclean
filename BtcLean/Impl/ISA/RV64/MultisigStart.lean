import BtcLean.Impl.ISA.RV64.MultisigCode
import BtcLean.Impl.ISA.RV64.MultisigHead
import BtcLean.Impl.ISA.RV64.MultisigRemoving

/-!
  # The start of the walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * After the removal of the signatures every run reaches the head of the walk
    with no key and no signature used.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp keys sigs : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost : Nat} {flags : Script.Flags}
  {script code : List UInt8} {start : Memory} {recs : List Word} {s : State}

/-- From the end of the removal to the head of the walk. -/
theorem Removing.next
    (at_ : Removing p H I sp depth c flags start keys sigs recs cost c.sigs.length code s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) :
    CheckedArrives p s (fun t => ∃ src cap,
      Head p H I sp depth c flags start keys sigs recs src cap code cost 0 0 t) := by
  obtain ⟨pc, ⟨stack, thread, self⟩, ⟨-, idx⟩, ⟨wide, table⟩, ⟨src, cap, r5, r6, r8, coded⟩,
    paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self idx wide table r5 r6 r8 coded paused tables
  subst pc
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, sp1, g1, a5, a6, a7, a8, a10, a12, a16, mem1⟩ :=
    endRemoval (r := r) (env.seat paused.frame frame) stack idx (paused.words.get rfl) le_rfl
  dsimp only at pc1 sp1 g1 a5 a6 a7 a8 a10 a12 a16 mem1
  subst pc1 mem1
  obtain ⟨u, path2, pc2, sp2, g2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b15, b16, b17, b18,
    mem2⟩ := startWalk (r := r1) (env.seat paused.frame frame) sp1 (paused.words.get rfl)
      (paused.words.get rfl) (paused.words.get rfl) (paused.words.get rfl)
  rw [a6, r6, a8, r8, a5, r5] at mem2
  obtain ⟨paused2, spent2⟩ := paused.puts (q := walkWords c keys sigs src cap code.length)
    (n := 520) frame mem2 rfl (by decide) rfl
  refine ⟨u, path1.trans path2, src, cap, pc2, g2.trans (g1.trans thread), ⟨sp2,
    b5.trans (a5.trans r5), b6.trans (a6.trans r6), b8.trans (a8.trans r8),
    b7.trans (a7.trans wide), b9.trans (word_succ _), b10.trans (a10.trans self), b11,
    b12.trans a12, b15, b16.trans (a16.trans table), b17, b18⟩, ?_,
    ⟨paused2, tables.spent paused.lower spent2 (.frame (by decide)),
      coded.spent paused.frame.held spent2 (.one (by decide))⟩, Nat.zero_le _, Nat.zero_le _⟩
  rw [b13]
  rfl

end BtcLean.Impl.ISA.RV64.Multisig
