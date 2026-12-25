import BtcLean.Impl.ISA.RV64.MultisigBegin
import BtcLean.Impl.ISA.RV64.MultisigFiling
import BtcLean.Impl.ISA.RV64.MultisigKeys
import BtcLean.Impl.ISA.RV64.MultisigSigs

/-!
  # Between the first two loops of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * After the last key the opcode takes the number of signatures off the main
    stack and prepares an empty table for them.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Operand Seen Low count_word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost d : Nat}
  {flags : Script.Flags} {script : List UInt8} {start : Memory} {s : State}

/-- Two ranges next to each other. -/
private theorem both {a b : Word} {n : Nat} (low : DisjointRead a n b 520)
    (high : DisjointRead a n (b + word 520) 32) : DisjointRead (b + word 0) 552 a n := by
  have all : DisjointRead a n b 552 := fun i hi => by
    rcases Nat.lt_or_ge i 520 with lt | ge
    · exact low i lt
    have := high (i - 520) (by omega)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' ge] at this
  simpa [word] using all.flip

/-- From the end of the first loop to the start of the second loop. The number of
signatures is on top of `d` other items. -/
theorem Taking.next
    (at_ : Taking p H I sp depth c start keys c.keys.length cost (d + 1) c.keys.length s)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (need : decode c.need.bytes = c.sigs.length ∧ c.need.bytes.length ≤ 4)
    (place : Operand p I c.main start d c.need)
    (apart : DisjointRead keys (24 * c.keys.length) (sp + word 520) 32)
    (room : cost + H.charge (8 * c.sigs.length) ≤ H.room start) (tables : MakesTables p lib H) :
    Served p lib (fun t => ∃ sigs, Filing p H I sp depth c flags start keys sigs
      (cost + H.charge (8 * c.sigs.length)) d [] t) s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, block, taken, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused block taken
  subst pc
  have limit := frame.counts
  have small : (word c.sigs.length).toNat = c.sigs.length := word_nat (by omega)
  have large : (word c.keys.length).toNat = c.keys.length := word_nat (by omega)
  -- The loop is over.
  refine .block (askNeed (r := r) (env.seat paused.frame frame) stack r8 r6 le_rfl)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [r9, r10] at mem1
  obtain ⟨paused1, spent1⟩ := paused.puts (n := 520)
    (q := (184, word c.keys.length) :: (328, keys) :: fixedWords c) frame mem1 rfl (by decide) rfl
  have block1 := block.spent spent1
  have taken1 := taken.spent spent1 block.own.safe le_rfl (block.clear_frame paused.lower)
  refine .block (popNeed (r := r1) (env.seat paused1.frame frame) sp1 (paused1.words.get rfl))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, a2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 a2 mem2
  subst pc2 mem2
  -- PopInt returns the number of signatures.
  refine .block (env.popInt (s := ⟨_, r2, m2⟩) paused1.frame frame (show 16 ≤ 648 by decide)
    place need.2 paused1.items rfl link2 (by decide) sp2
    (g2.trans (g1.trans thread)) a2) fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, t10, t11, spent3, depth3⟩ => ?_
  dsimp only at pc3 sp3 g3 t10 t11 spent3 depth3
  subst pc3
  rw [count_word need.1] at t10
  have paused3 := paused1.pop (n := 8) env frame spent3 rfl (by decide) depth3
  have block3 := block1.spent spent3
  have low : Low 520 sp c.vm [(sp + word 8, 8), (c.vm + 296, 8)] := fun r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact .inl ⟨8, rfl, show 8 + 8 ≤ 520 by decide⟩
    exact Low.engine (off := 296) (by decide) r one
  have taken3 := taken1.spent spent3 block1.own.safe le_rfl (block1.clear_low paused1.lower low)
  -- The opcode compares it with the number of keys.
  refine .block (countSigs (r := r3) (env.seat paused3.frame frame) sp3 t10 t11
    (by rw [small, large]; exact limit.2) (by rw [large]; exact limit.1) (paused3.words.get rfl))
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, t12, _, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 t12 mem4
  subst pc4 mem4
  by_cases few : c.sigs.length ≤ 4
  · refine .block (sigsHere (r := r4) (env.seat paused3.frame frame) sp4 t12 (by omega))
      fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, t6, t8, t9, t10, t12, mem5⟩ => .done ⟨sp + word 520, ?_⟩
    dsimp only at pc5 sp5 g5 t6 t8 t9 t10 t12 mem5
    obtain ⟨paused5, spent5⟩ := paused3.puts (n := 552) (q := filingWords c keys) frame mem5 rfl
      (by decide) rfl
    have done := paused5.raise (more := cost + H.charge (8 * c.sigs.length)) (Nat.le_add_right _ _)
    refine ⟨pc5, ⟨sp5, g5.trans (g4.trans g3)⟩, ⟨t6, t8, t9⟩, ⟨t10, t12⟩, ?_, ?_⟩
    · simpa using done
    refine ⟨block3.spent spent5, paused5.buffer frame (by decide) (by omega) rfl,
      ?_, taken3.spent spent5 block3.own.safe le_rfl ?_, by simp, by simp, by simp, .nil,
      by simp, by simp, by simp⟩
    · simpa using apart.field 0 (8 * c.sigs.length) (by omega)
    exact .single (both (block3.below paused3.lower) apart)
  refine .block (sigsAsk (r := r4) (env.seat paused3.frame frame) sp4 t12 (by omega))
    fun ⟨_, r5, m5⟩ ⟨pc5, back5, sp5, g5, t10, t11, t12, mem5⟩ => ?_
  dsimp only at pc5 back5 sp5 g5 t10 t11 t12 mem5
  obtain ⟨paused5, spent5⟩ := paused3.puts (n := 520) (q := filingWords c keys) frame mem5 rfl
    (by decide) rfl
  have block5 := block3.spent spent5
  have taken5 := taken3.spent spent5 block3.own.safe le_rfl (block3.clear_frame paused3.lower)
  refine paused5.table (el := ⟨btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType, 8⟩)
    env frame tables rfl (by simp [elements]) (env.data _ (.tail _ (.head _))) pc5 back5
    (by decide) sp5 (g5.trans (g4.trans g3)) t10 (l := 0) ⟨t11, t12⟩ (Nat.zero_le _) (by omega)
    room fun r6 m6 sp6 g6 paused6 block6 fresh spent6 => ?_
  refine .block (sigsMade (r := r6) (env.seat paused6.frame frame) sp6
    (paused6.words.get (off := 232) rfl) (paused6.words.get (off := 224) rfl))
    fun ⟨_, r7, m7⟩ ⟨pc7, sp7, g7, t6, t8, t9, t10, t12, mem7⟩ => .done ⟨r6 10, ?_⟩
  dsimp only at pc7 sp7 g7 t6 t8 t9 t10 t12 mem7
  subst mem7
  refine ⟨pc7, ⟨sp7, g7.trans g6⟩, ⟨t6, t8, t9⟩, ⟨t10, t12⟩, ?_, ?_⟩
  · simpa using paused6
  exact ⟨block5.spent spent6, block6, (block5.own.miss fresh).flip,
    taken5.spent spent6 block5.own.safe le_rfl (fun _ no => by cases no), by simp, by simp,
    by simp, .nil, by simp, by simp, by simp⟩

end BtcLean.Impl.ISA.RV64.Multisig
