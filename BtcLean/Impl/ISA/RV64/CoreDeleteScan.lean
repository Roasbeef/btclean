import BtcLean.Impl.ISA.RV64.CoreDeleteInput
import BtcLean.Impl.ISA.RV64.CoreDeleteInsert
import BtcLean.Impl.ISA.RV64.CoreDeleteSkip
import BtcLean.Impl.ISA.RV64.CoreReader
import BtcLean.Impl.ISA.Spend.ScriptDeletion

/-!
  # The scan loop of FindAndDelete on RV64

  Each pass skips the copies of the pattern at the iterator, reads one
  opcode and keeps it. The loop ends when no opcode can be read.

  Checked claims:
  * At the end the new script and the unread rest form the reference
    result.
  * Without a match the new script is the read part of the old one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDeleteFrom)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Counts.value Counts.add)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {sp cell back script pattern ptr pdata : Word}
  {mine news : List (Word × Nat)} {k cap pcap found q : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {code pat out : List UInt8}

/-- The state at the end of the scan. -/
def Scanned (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (k : Nat) (g : Nat → Word)
    (sp cell back script pattern ptr : Word) (code pat : List UInt8) (v : State) : Prop :=
  ∃ d c news steps cur out q found, v.pc = delete + 536 ∧
    DeleteLive g v.regs sp script pattern (ptr + word code.length) found ∧
    v.regs 22 = word (sizeField c out.length) ∧ v.regs 8 = ptr + word q ∧
    v.regs 9 = word (code.length - q) ∧ v.regs 18 = word (code.length - q) ∧
    GrowthLeft code.length c steps ∧
    DeleteMemory H S base start mine news (k + steps) g sp cell back cur d c out v.mem ∧
    q ≤ code.length ∧ out.length ≤ q ∧ found ≤ code.length ∧
    out ++ code.drop q = findAndDeleteFrom pat code ∧ (found = 0 → out ++ code.drop q = code)

/-- The scan from any opcode boundary. -/
theorem deleteScan (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (source : DeleteInput H S base start mine sp script ptr cap code)
    (target : DeleteInput H S base start mine sp pattern pdata pcap pat) (some : 0 < pat.length)
    (shortp : pat.length < 2 ^ 30) (limit : slack code.length ≤ heapLimit)
    (next : ∀ v, Scanned H S base start mine k g sp cell back script pattern ptr code pat v →
      Served p lib post v)
    (state : Appended H S base start mine k code.length g sp cell back script pattern
      (ptr + word code.length) (ptr + word q) found out u)
    (progress : DeleteProgress code pat out q found) : Served p lib post u := by
  have lim : heapLimit = 57344 := rfl
  have most : code.length ≤ 40000 := by unfold slack at limit; omega
  have room := frame.room ses
  have access := target.access ses
  have readc := source.contents ses frame
  induction left : code.length - q using Nat.strongRecOn generalizing q u out found with
  | _ rem ih =>
  subst left
  obtain ⟨d, c, news, steps, pc, live, size, grow, mem⟩ := state
  have target1 := target.now frame mem.frame.trail
  have linked1 := ses.code mem.frame.work
  obtain ⟨within, total, whole, few, short⟩ := progress
  obtain ⟨pc0, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t1, path1, pc1, seek1, mem1⟩ := seekEnter linked1 room live size mem.frame.iter
    (rem := code.length - q) (by rw [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within])
    (by omega) (field_access access target.align 28#64 4 (by decide) (by decide)) target1 shortp
  obtain ⟨pc1', r1, m1⟩ := t1
  dsimp only at *
  subst pc1 mem1
  have field : pcap ≠ 0 → readLE m1 pattern 8 = pdata := by
    intro ne
    rcases target1.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none ne
    · exact block.ptr
  obtain ⟨t2, path2, j, pc2, keep2, fit2, seek2, iter2, drop2⟩ := deleteSkip linked1 room seek1
    within (by omega) some shortp few mem.frame.iter
    (first_access access target.align 8 (by decide) (by decide)) field
    (target.contents ses frame) readc target.away.reads (target.place frame).2.reads
    (source.place frame).2.reads target1.bytes (source.now frame mem.frame.trail).bytes
  have mem2 := mem.move frame keep2 (by decide) (by decide) iter2
  -- the next opcode
  have linked2 := ses.code mem2.frame.work
  obtain ⟨pc2', r2, m2⟩ := t2
  dsimp only at *
  subst pc2
  obtain ⟨t3, path3, call3, a0, a1, a2, a3⟩ := deleteAsk linked2 room seek2.live mem2.frame.args
    (source.access ses) source.align (source.now frame mem2.frame.trail) (by omega)
  obtain rfl : t3.mem = m2 := call3.mem
  have restLen : (code.drop (q + j * pat.length)).length = code.length - (q + j * pat.length) :=
    List.length_drop
  have part3 := source.part frame (q := q + j * pat.length)
    (n := code.length - (q + j * pat.length)) (by omega) (by omega)
  rw [← restLen, List.take_length] at part3
  have value : (word (code.drop (q + j * pat.length)).length).toNat = _ :=
    Counts.value (by omega)
  have readq : Span p.readable (ptr + word (q + j * pat.length))
      (code.drop (q + j * pat.length)).length := readc.field _ _ (by omega)
  obtain ⟨t4, path4, site4, keep4, answer⟩ := readToken (depth := 4096) (size := 224) (it := 64#64)
    (op := 60#64) (by decide) linked2 call3 (by decide) room (frame.seen ses mem2.frame.work) a0 a2
    a3 (by rw [a1, restLen, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' fit2]) iter2
    part3.frame.reads readq (by omega) (ses.ends readq)
    ((mem2.frame.trail.keeps.argument (value.symm ▸ part3.own)
      (.single (value.symm ▸ part3.frame.reads))).trans part3.bytes)
  have mem4 := mem2.move frame keep4 (by decide) (by decide) rfl
  have live4 := seek2.live.call (site4.top.trans seek2.live.top.symm) site4.kept
  have cur4 := (site4.kept 8 (by simp [saved])).trans seek2.cur
  have raw4 := (site4.kept 9 (by simp [saved])).trans seek2.raw
  have rest4 := (site4.kept 18 (by simp [saved])).trans seek2.rest
  have size4 := (site4.kept 22 (by simp [saved])).trans seek2.result
  have linked4 := ses.code mem4.frame.work
  have step : j ≤ j * pat.length := Nat.le_mul_of_pos_right j some
  have path : CheckedTrace p _ t4 := (path1.trans (path2.trans path3)).trans path4
  refine .code path ?_
  generalize at_ : q + j * pat.length = z at *
  obtain ⟨pc4, r4, m4⟩ := t4
  obtain ⟨pc4', top4, -⟩ := site4
  dsimp only at *
  subst pc4'
  unfold Core.ReadResult at answer
  cases parse : Scan.read (code.drop z) with
  | none =>
    rw [parse] at answer
    obtain ⟨t5, path5, pc5, mem5, regs5⟩ := deleteLast linked4 answer.1
    have rest := Spend.deleteFrom_none drop2 parse
    refine .code path5 (next t5 ⟨d, c, news, steps, _, out, z, found + j, pc5, regs5 ▸ live4,
      regs5 ▸ size4, regs5 ▸ cur4, regs5 ▸ raw4, regs5 ▸ rest4, grow, mem5 ▸ mem4, fit2, by omega,
      by omega, rest ▸ total, fun none => ?_⟩)
    obtain rfl : z = q := by
      have : j = 0 := by omega
      simpa [this] using at_.symm
    rw [whole (by omega), List.take_append_drop]
  | some token =>
    obtain ⟨token, rest⟩ := token
    rw [parse] at answer
    obtain ⟨yes, -, moved⟩ := answer
    obtain ⟨rfl, len, pos, kept⟩ := Spend.deleteFrom_some drop2 parse
    rw [List.length_drop] at len
    obtain ⟨t5, path5, pc5, mem5, cur5, same5⟩ := deleteFound (cap := c) linked4 room live4 yes
      moved size4 (by omega) (by
        rintro rfl
        rcases mem4.object.form with ⟨le, -⟩ | ⟨bad, -⟩
        · exact le
        · omega)
    have keptPart := source.part frame (q := z) (n := token.byteSize) (by omega) (by omega)
    have newLen : ((code.drop z).take token.byteSize).length = token.byteSize := by
      rw [List.length_take, List.length_drop]
      omega
    have ahead : ptr + word z + word token.byteSize = ptr + word (z + token.byteSize) := by
      rw [BitVec.add_assoc, Counts.add]
    rw [moved, ahead] at mem4
    refine .code path5 (deleteInsert ses frame (mem5 ▸ mem4) grow (by rw [newLen]; omega) limit
      pc5 ⟨live4.same fun j mem => same5 j (by simp at mem ⊢; omega),
        (same5 8 (by simp)).trans cur4, by rw [cur5, newLen]⟩ ((same5 22 (by simp)).trans size4)
      (by rw [newLen, ahead]) keptPart fun v state => ?_)
    refine ih (code.length - (z + token.byteSize)) (by omega) state
      ⟨by omega, ?_, fun none => ?_, by omega, ?_⟩ rfl
    · rw [← total, kept, List.append_assoc, List.drop_drop]
    · obtain rfl : z = q := by
        have : j = 0 := by omega
        simpa [this] using at_.symm
      rw [whole (by omega), List.take_add]
    · rw [List.length_append, newLen]
      omega

end BtcLean.Impl.ISA.RV64.CoreSpend
