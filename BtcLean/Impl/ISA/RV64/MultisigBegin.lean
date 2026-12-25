import BtcLean.Impl.ISA.MultisigFinalCode
import BtcLean.Impl.ISA.RV64.MultisigOpen
import BtcLean.Impl.ISA.RV64.MultisigPops
import BtcLean.Impl.ISA.RV64.MultisigTable
import BtcLean.Impl.ISA.RV64.MultisigTaking

/-!
  # The start of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * From its entry the opcode takes the number of keys off the main stack,
    counts the keys as operations and prepares an empty table for them.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Operand Seen count_word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e d : Nat}
  {flags : Script.Flags} {script : List UInt8} {start : Memory} {s : State}

/-- A new table for the keys, which lies outside the buffer for the
signatures. -/
def Opened (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (d : Nat) (t : State) : Prop :=
  ∃ table,
    Taking p H I sp depth c start table c.keys.length (H.charge (24 * c.keys.length)) d 0 t ∧
    DisjointRead table (24 * c.keys.length) (sp + word 520) 32

/-- From the entry to the call of PopInt. -/
theorem Paused.opens (h : Paused p H I sp depth c start d c.ops 0 [(600, c.outer)] s.mem)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
    (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm) :
    CheckedArrives p s fun t => t.pc = btcdRV64StackPopIntBase ∧
      t.regs 1 = btcdRV64OpCheckMultiSigBase + 72 ∧ t.regs 2 = sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 = c.vm + 288 ∧ Paused p H I sp depth c start d c.ops 0
        [(0, c.back), (640, c.vm), (352, c.vm + 288), (600, c.outer)] t.mem := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc back stack thread self
  subst pc
  have deep := frame.deep.1
  dsimp only at deep
  have held := h.frame.held
  have bound := h.frame.bound
  have base := (held.base held.write).1
  dsimp only at bound base
  have low : (sp + 128).toNat = sp.toNat + 128 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change sp.toNat + 128 < _; omega)
  have legacy : readLE m (c.vm + 424) 8 = 0 := by
    have own := env.fixed.2.2.field 40 8 (by decide)
    rw [BitVec.add_assoc] at own
    exact (h.frame.read own).trans env.tap
  obtain ⟨⟨_, r1, m1⟩, path, pc1, link1, sp1, g1, t10, mem1⟩ :=
    openFrame (r := r) (env.seat h.frame frame) stack back
      (by rw [thread]; exact ⟨h.frame.guard.1, h.frame.guard.2.1⟩)
      (by rw [thread, h.frame.read h.frame.guard.2.2, low]; omega) self legacy
  exact ⟨_, path, pc1, link1, sp1, g1.trans thread, t10,
    (h.puts (n := 648) frame mem1 rfl le_rfl rfl).1⟩

/-- From the entry to the first loop. The number of keys is on top of `d` other
items. -/
theorem Paused.begin (h : Paused p H I sp depth c start (d + 1) c.ops 0 [(600, c.outer)] s.mem)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (total : decode c.total.bytes = c.keys.length ∧ c.total.bytes.length ≤ 4)
    (place : Operand p I c.main start d c.total)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
    (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm)
    (room : H.charge (24 * c.keys.length) ≤ H.room start) (tables : MakesTables p lib H) :
    Served p lib (Opened p H I sp depth c start d) s := by
  have limit := frame.counts
  have ops := frame.ops
  have small : (word c.keys.length).toNat = c.keys.length := word_nat (by omega)
  refine .block (h.opens env frame pc back stack thread self)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, paused1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 t10 paused1
  subst pc1
  -- PopInt returns the number of keys.
  refine .block (env.popInt (s := ⟨_, r1, m1⟩) paused1.frame frame (show 16 ≤ 648 by decide)
    place total.2 paused1.items rfl link1 (by decide) sp1
    g1 t10) fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, t10, t11, spent2, depth2⟩ => ?_
  dsimp only at pc2 sp2 g2 t10 t11 spent2 depth2
  subst pc2
  rw [count_word total.1] at t10
  have paused2 := paused1.pop (n := 8) env frame spent2 rfl (by decide) depth2
  -- The opcode counts the keys.
  refine .block (countKeys (r := r2) (ops := word c.ops) (env.seat paused2.frame frame) sp2 t10 t11
    (by omega) (paused2.words.get rfl) paused2.count (by rw [small, word_nat] <;> omega)
    (env.update (off := 376) (by decide) rfl)) fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, t12, t5, mem3⟩ => ?_
  dsimp only at pc3 sp3 g3 t12 t5 mem3
  subst pc3
  rw [show word c.ops + word c.keys.length = word (c.ops + c.keys.length) from
    (BitVec.ofNat_add _ _).symm] at mem3
  have paused3 := paused2.counted env frame rfl (ops' := c.ops + c.keys.length)
  rw [← mem3] at paused3
  by_cases few : c.keys.length ≤ 1
  · refine .block (keysHere (r := r3) (env.seat paused3.frame frame) sp3 t12 (by omega) t5)
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, _, t6, t8, t9, t10, t12, mem4⟩ => .done ?_
    dsimp only at pc4 sp4 g4 t6 t8 t9 t10 t12 mem4
    obtain ⟨paused4, -⟩ := paused3.puts (n := 648) (q := fixedWords c) frame mem4 rfl le_rfl rfl
    have done := paused4.raise (more := H.charge (24 * c.keys.length)) (Nat.zero_le _)
    exact ⟨sp + word 552, ⟨pc4, ⟨sp4, g4.trans (g3.trans g2)⟩, ⟨t6, t8, t9⟩, ⟨t10, t12⟩, done,
      paused4.buffer frame (by decide) (by omega) rfl, fun j x no => absurd no (Nat.not_lt_zero _),
      ⟨Nat.zero_le _, le_rfl, by omega⟩⟩, Segwit.gap_disjoint (by omega) (by omega) (by decide)⟩
  refine .block (keysAsk (r := r3) (env.seat paused3.frame frame) sp3 t12 (by omega))
    fun ⟨_, r4, m4⟩ ⟨pc4, back4, sp4, g4, t10, t11, t12, mem4⟩ => ?_
  dsimp only at pc4 back4 sp4 g4 t10 t11 t12 mem4
  obtain ⟨paused4, -⟩ := paused3.puts (n := 648) (q := fixedWords c) frame mem4 rfl le_rfl rfl
  refine paused4.table (el := ⟨btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType, 24⟩) env frame
    tables rfl (by simp [elements]) (env.data _ (.head _)) pc4 back4 (by decide) sp4
    (g4.trans (g3.trans g2)) t10 (l := 0) ⟨t11, t12⟩ (Nat.zero_le _) (by omega)
    (by rw [Nat.zero_add]; exact room) fun r5 m5 sp5 g5 paused5 block fresh _ => ?_
  refine .block (keysMade (r := r5) (env.seat paused5.frame frame) sp5 (paused5.words.get rfl)
    (paused5.words.get rfl)) fun ⟨_, r6, m6⟩ ⟨pc6, sp6, g6, _, t6, t8, t9, t10, t12, mem6⟩ =>
      .done ?_
  dsimp only at pc6 sp6 g6 t6 t8 t9 t10 t12 mem6
  subst mem6
  rw [Nat.zero_add] at paused5
  refine ⟨r5 10, ⟨pc6, ⟨sp6, g6.trans g5⟩, ⟨t6, t8, t9⟩, ⟨t10, t12⟩, paused5, block,
    fun j x no => absurd no (Nat.not_lt_zero _), ⟨Nat.zero_le _, le_rfl, limit.1⟩⟩, ?_⟩
  exact GoHeap.free_apart fresh ((paused4.frame.slot (off := 520) (k := 32)
    (show 520 + 32 ≤ 648 by decide)).mono fun _ safe => safe.live)

end BtcLean.Impl.ISA.RV64.Multisig
