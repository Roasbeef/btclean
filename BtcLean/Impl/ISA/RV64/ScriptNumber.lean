import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.Spend.NumberBytes

/-!
  # The RV64 number parser of btcd

  btcd's MakeScriptNum turns a stack item into a signed number. The caller
  gives the limit of four bytes. Consensus does not require the minimal
  encoding, so that test is off.

  Checked claims:
  * Every item of at most four bytes gives its Script number and no error.
  * The call writes only its link and the slot of its first argument.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptNumber

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.Spend (append_byte sign_byte)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp data : Word}

set_option hygiene false in
/-- Start a block at the given offset of MakeScriptNum. The numbers are the start
and the length of the region that the block decodes. -/
macro "number_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64MakeScriptNum $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_))

/-- MakeScriptNum opens its frame. The item has at most four bytes, and the
minimal encoding is not required. -/
theorem openNumber {n : Nat} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat)
    (write : Span p.writable sp 64) (align : sp.toNat % 8 = 0)
    (len : r 11 = word n) (few : n ≤ 4) (four : r 14 = 4) (lax : r 13 &&& 255 = 0) :
    CheckedArrives p ⟨btcdRV64MakeScriptNumBase, r, m⟩ (fun t =>
      t.pc = (if n = 0 then btcdRV64MakeScriptNumBase + 208 else btcdRV64MakeScriptNumBase + 314) ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        (n ≠ 0 → t.regs 5 = r 10 ∧ t.regs 6 = 0 ∧ t.regs 7 = 0 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = word n) ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) := by
  rw [show btcdRV64MakeScriptNumBase = btcdRV64MakeScriptNumBase + BitVec.ofNat 64 0 from rfl]
  number_piece 0 314
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  have wide : (word n).toInt = n ∧ (r 14).toInt = 4 := by
    rw [four]; interval_cases n <;> decide
  rw [len, ite_eq_right (by simp only [wide]; simpa using few)]
  rv_block mapped
  rw [lax, ite_eq_left (by decide)]
  rv_block mapped
  subst eq
  by_cases zero : n = 0
  · subst zero
    rw [len, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, fun h => absurd rfl h, by simp [puts]⟩
  rw [len, ite_eq_right (by interval_cases n <;> simp_all [word])]
  rv_block mapped
  exact ⟨_, .refl, by rw [ite_eq_right zero]; rfl, BitVec.add_zero _, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, len⟩, by simp [puts]⟩

/-- One byte of the number. -/
theorem round {i n : Nat} {b acc : Word}
    (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size) (few : n ≤ 4)
    (more : i < n) (len : r 11 = word n) (idx : r 7 = word i) (at_ : r 10 = data + word i)
    (sum : r 6 = acc) (allow : p.readable (data + word i)) (byte : readLE m (data + word i) 1 = b) :
    CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeScriptNumBase + 314 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧
        t.regs 11 = word n ∧ t.regs 7 = word (i + 1) ∧ t.regs 10 = data + word (i + 1) ∧
        t.regs 6 = acc ||| b <<< (8 * i) ∧ t.mem = m) := by
  have down : CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t = ⟨btcdRV64MakeScriptNumBase + 276, r, m⟩) := by
    number_piece 314 4
    rv_block mapped
    rw [len, idx, ite_eq_left (by interval_cases n <;> interval_cases i <;> decide)]
    subst eq
    exact ⟨_, .refl, rfl⟩
  obtain ⟨_, path, rfl⟩ := down
  suffices h : CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 276, r, m⟩ _ by
    obtain ⟨t, more, done⟩ := h
    exact ⟨t, path.trans more, done⟩
  number_piece 276 38
  rv_block mapped 38
  simp only [at_, idx, byte, sum]
  refine ⟨byte_access allow, _, .refl, ?_⟩
  subst eq
  refine ⟨rfl, rfl, rfl, rfl, len, by simp [word, put, BitVec.ofNat_add], ?_, ?_, rfl⟩
  · change data + word i + 1 = _
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have small : i < 4 := by omega
  have ones (x : Word) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp only [put]
  interval_cases i <;> simp [word, ones]

/-- An empty item is zero. -/
theorem emptyNumber {ra : Word} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase + 208, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
        t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64MakeScriptNumBase
      btcdRV64MakeScriptNum.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

/-- After the last byte the sign is applied. -/
theorem closeNumber {n : Nat} {last acc ra : Word}
    (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size) (few : n < 4)
    (len : r 11 = word (n + 1)) (idx : r 7 = word (n + 1)) (at_ : r 5 = data) (sum : r 6 = acc)
    (allow : p.readable (data + word n)) (byte : readLE m (data + word n) 1 = last)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = (if last &&& 128 = 0 then acc else -(acc &&& ~~~((128 : Word) <<< (8 * n)))) ∧
        t.regs 11 = 0 ∧
        t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64MakeScriptNumBase
      btcdRV64MakeScriptNum.size) := Need.some.mpr run
  have back : word (n + 1) + -1 = word n := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  rv_block image
  rw [len, idx, ite_eq_right (by simp)]
  rv_block image
  simp only [len, at_, back, byte]
  refine ⟨byte_access allow, ?_⟩
  by_cases plain : last &&& 128 = 0
  · rw [ite_eq_left (by simpa using plain), ite_eq_left plain]
    rv_block image
    simp only [stack, link]
    exact ⟨read, even, trivial, trivial, sum, trivial⟩
  rw [ite_eq_right (by simpa using plain), ite_eq_right plain]
  rv_block image
  simp only [stack, link, sum]
  refine ⟨read, even, trivial, trivial, ?_, trivial⟩
  have mask : ((128#64 <<< (word n <<< 3 &&& 63).toNat &&&
      0 - if (word n <<< 3 &&& 255).toNat < (64#64).toNat then 1 else 0) ^^^ -1) =
      ~~~((128 : Word) <<< (8 * n)) := by interval_cases n <;> decide
  erw [mask]
  exact BitVec.zero_sub _

/-- A single byte as a read. -/
theorem read_one (m : Memory) (a : Word) : readLE m a 1 = (m a).zeroExtend 64 := by
  simp [readLE]

/-- MakeScriptNum returns the value of an item of at most four bytes. -/
theorem makeNumber_run {bytes : List UInt8}
    (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp + 48) (even : r 1 &&& ~~~1 = r 1)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat) (read : Span p.readable sp 64)
    (write : Span p.writable sp 64) (align : sp.toNat % 8 = 0)
    (data : ∀ i (h : i < bytes.length), p.readable (r 10 + word i) ∧
      m (r 10 + word i) = bytes[i].toBitVec ∧ 64 ≤ (r 10 + word i - sp).toNat)
    (len : r 11 = word bytes.length) (few : bytes.length ≤ 4) (four : r 14 = 4)
    (lax : r 13 &&& 255 = 0) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = BitVec.ofInt 64 (decode bytes) ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) := by
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, regs1, mem1⟩ := openNumber image run stack guard room
    write align len few four lax
  dsimp only at pc1 sp1 g1 regs1 mem1
  subst pc1
  have only : Changes [(sp + word 0, 64)] m m1 := mem1 ▸
    Segwit.puts_changes (parts := [(0, 64)]) rfl
  rw [show sp + word 0 = sp from BitVec.add_zero _] at only
  have image1 := only.mapped (.single (Deletion.codeApart write run.2)) image
  have link : readLE m1 sp 8 = r 1 := by
    rw [mem1]
    simpa [word] using Segwit.puts_new (m := m) (sp := sp) (off := 0)
      (l := [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) rfl
  have home := slot_first 8 read align (by decide) (by decide)
  by_cases empty : bytes.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    obtain ⟨before, after, more, ret, last,
      done⟩ := emptyNumber (r := r1) image1 run sp1 link even home
    refine ⟨before, after, path.trans (by simpa using more), ret, last, ?_⟩
    obtain ⟨a, b, c, d, e, f⟩ := done
    exact ⟨a, b, c.trans g1, by rw [d]; rfl, e, f.trans mem1⟩
  obtain ⟨five, six, seven, ten, eleven⟩ := regs1 empty
  have byte (i : Nat) (h : i < bytes.length) : p.readable (r 10 + word i) ∧
      readLE m1 (r 10 + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
    obtain ⟨allow, value, off⟩ := data i h
    refine ⟨allow, ?_⟩
    rw [read_one, only _ fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact off, value]
  have loop (i : Nat) (le : i ≤ bytes.length) :
      CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r1, m1⟩ (fun t =>
        t.pc = btcdRV64MakeScriptNumBase + 314 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
          t.regs 5 = r 10 ∧ t.regs 11 = word bytes.length ∧ t.regs 7 = word i ∧
          t.regs 10 = r 10 + word i ∧ t.regs 6 = word (littleEndianValue (bytes.take i)) ∧
          t.mem = m1) := by
    induction i with
    | zero => exact ⟨_, .refl, rfl, sp1, g1, five, eleven, seven, by simp [ten, word], six, rfl⟩
    | succ i ih =>
      obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, a2, len2, idx2, at2, sum2, mem2⟩ := ih (by omega)
      dsimp only at pc2 sp2 g2 a2 len2 idx2 at2 sum2 mem2
      subst pc2 mem2
      obtain ⟨t, path3, pc3, sp3, g3, a3, len3, idx3, at3, sum3, mem3⟩ := round image1 run few le
        len2 idx2 at2 sum2 (byte i le).1 (byte i le).2
      refine ⟨t, path2.trans path3, pc3, sp3.trans sp2, g3.trans g2, a3.trans a2, len3, idx3, at3,
        ?_, mem3⟩
      have small : (bytes.take i).length = i := by rw [List.length_take]; omega
      have step := append_byte (bytes.take i) bytes[i] (by omega)
      rw [small] at step
      rw [sum3, step, List.take_append_getElem]
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, a2, len2, idx2, at2, sum2, mem2⟩ := loop _ le_rfl
  dsimp only at pc2 sp2 g2 a2 len2 idx2 at2 sum2 mem2
  subst pc2 mem2
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero empty
  rw [Nat.succ_eq_add_one] at size
  have at_ := byte n (by omega)
  rw [size] at len2 idx2
  obtain ⟨before, after, more, ret, last,
    done⟩ := closeNumber image1 run (by omega) len2 idx2 a2 sum2
    at_.1 at_.2 sp2 link even home
  refine ⟨before, after, (path.trans (by simpa [empty] using path2)).trans more, ret, last, ?_⟩
  obtain ⟨a, b, c, d, e, f⟩ := done
  have parts : bytes = bytes.take n ++ [bytes[n]] := by
    rw [List.take_append_getElem, ← size, List.take_length]
  have small : (bytes.take n).length = n := by rw [List.length_take]; omega
  have value := sign_byte (bytes.take n) bytes[n] (by omega)
  rw [← parts, small] at value
  rw [List.take_length] at d
  exact ⟨a, b, c.trans g2, d.trans value, e, f.trans mem1⟩

end BtcLean.Impl.ISA.RV64.ScriptNumber
