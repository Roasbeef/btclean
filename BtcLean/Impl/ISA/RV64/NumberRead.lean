import BtcLean.Impl.ISA.RV64.HandlerBox
import BtcLean.Impl.ISA.RV64.HandlerCall
import BtcLean.Impl.ISA.RV64.NumberReadCode
import BtcLean.Impl.ISA.Spend.NumberWide

/-!
  # btcd's RV64 number parser for every item

  This module joins the pieces of MakeScriptNum. The limit is four bytes for
  the numeric opcodes and five for the timelock opcodes.

  Checked claims:
  * An item within the limit gives its Script number and no error.
  * A longer item gives an error.
  * The parser changes one argument slot of its caller and nothing else that is
    in use.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Spend (append_byte_wide sign_byte_wide)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

/-- What the number parser returns for an item: a number and nil, or an error. -/
def Parsed (limit : Nat) (bytes : List UInt8) (value err : Word) : Prop :=
  match ScriptNum.read false limit bytes with
  | some n => value = BitVec.ofInt 64 n ∧ err = 0
  | none => err ≠ 0

namespace NumberRead

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {k i : Nat}

/-- An item within the limit. -/
theorem parsed_some (few : bytes.length ≤ k) {value err : Word}
    (h : value = BitVec.ofInt 64 (ScriptNum.decode bytes) ∧ err = 0) :
    Parsed k bytes value err := by
  unfold Parsed ScriptNum.read
  simpa [Nat.not_lt.mpr few] using h

/-- An item above the limit. -/
theorem parsed_none (long : k < bytes.length) {value err : Word} (h : err ≠ 0) :
    Parsed k bytes value err := by
  unfold Parsed ScriptNum.read
  simpa [long] using h

/-- The bytes of the item in a memory. -/
def Shown (p : Permissions) (m : Memory) (data : Word) (bytes : List UInt8) : Prop :=
  ∀ i (h : i < bytes.length), p.readable (data + word i) ∧ m (data + word i) = bytes[i].toBitVec

/-- A single byte as a read. -/
theorem Shown.byte {data : Word} (h : Shown p m data bytes) (lt : i < bytes.length) :
    readLE m (data + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
  simp [readLE, (h i lt).2]

/-- The parser collects the bytes and applies the sign. -/
theorem collect {data ra : Word} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (shown : Shown p m data bytes) (few : bytes.length ≤ 5) (some : bytes.length ≠ 0)
    (five : r 5 = data) (six : r 6 = 0) (seven : r 7 = 0) (ten : r 10 = data)
    (eleven : r 11 = word bytes.length) (stack : r 2 = sp) (link : readLE m sp 8 = ra)
    (even : ra &&& ~~~1 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = BitVec.ofInt 64 (ScriptNum.decode bytes) ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  have loop (i : Nat) (le : i ≤ bytes.length) :
      CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
        t.pc = btcdRV64MakeScriptNumBase + 314 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
          t.regs 5 = data ∧ t.regs 11 = word bytes.length ∧ t.regs 7 = word i ∧
          t.regs 10 = data + word i ∧
          t.regs 6 = word (ScriptNum.littleEndianValue (bytes.take i)) ∧ t.mem = m) := by
    induction i with
    | zero => exact ⟨_, .refl, rfl, stack, rfl, five, eleven, seven, by simp [ten, word], six, rfl⟩
    | succ i ih =>
      obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, a2, len2, idx2, at2, sum2, mem2⟩ := ih (by omega)
      dsimp only at pc2 sp2 g2 a2 len2 idx2 at2 sum2 mem2
      subst pc2 mem2
      obtain ⟨t, path3, pc3, sp3, g3, a3, len3, idx3, at3, sum3, mem3⟩ := round image run few le
        len2 idx2 at2 sum2 (shown i le).1 (shown.byte le)
      refine ⟨t, path2.trans path3, pc3, sp3.trans sp2, g3.trans g2, a3.trans a2, len3, idx3, at3,
        ?_, mem3⟩
      have small : (bytes.take i).length = i := by rw [List.length_take]; omega
      have step := append_byte_wide (bytes.take i) bytes[i] (by omega)
      rw [small] at step
      rw [sum3, step, List.take_append_getElem]
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, a2, len2, idx2, at2, sum2, mem2⟩ := loop _ le_rfl
  dsimp only at pc2 sp2 g2 a2 len2 idx2 at2 sum2 mem2
  subst pc2 mem2
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero some
  rw [Nat.succ_eq_add_one] at size
  rw [size] at len2 idx2
  obtain ⟨t, more, a, b, c, d, e, f⟩ := OpCheckSig.returns_arrive (closeNumber image run
    (by omega) len2 idx2 a2 sum2 (shown n (by omega)).1 (shown.byte (by omega)) sp2 link even read)
  have parts : bytes = bytes.take n ++ [bytes[n]] := by
    rw [List.take_append_getElem, ← size, List.take_length]
  have small : (bytes.take n).length = n := by rw [List.length_take]; omega
  have value := sign_byte_wide (bytes.take n) bytes[n] (by omega)
  rw [← parts, small] at value
  rw [List.take_length] at d
  exact ⟨t, path2.trans more, a, b, c.trans g2, d.trans value, e, f⟩

end NumberRead

open NumberRead

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {x : Item} {d limit : Nat}

/-- MakeScriptNum reads an item with a limit of four or five bytes. -/
theorem makeNumber (code : Linked G.p G.I G.start (btcdRV64MakeScriptNumBase,
      btcdRV64MakeScriptNum)) (box : BoxCode G lib) (c : Calls G d btcdRV64MakeScriptNumBase s)
    (deep : 48 ≤ d) (seen : x.At G.p G.I s.mem) (ptr : s.regs 10 = x.ptr)
    (len : s.regs 11 = word x.bytes.length) (lax : s.regs 13 &&& 255 = 0)
    (four : s.regs 14 = word limit) (most : limit ≤ 5) (room : G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t →
      GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 8)] (G.H.charge 24) s.mem t.mem →
      Parsed limit x.bytes (t.regs 10) (t.regs 11) → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e seen ptr len lax four room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 48 := ⟨r 2 - word 48, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  have upper : r 2 + word 8 = f + word 56 := by rw [eq, BitVec.add_assoc]; rfl
  replace k : ∀ t : State, t.pc = r 1 → t.regs 2 = f + word 48 → t.regs 27 = r 27 →
      GoSpent G.H (f + word 48) [(f + word 56, 8)] (G.H.charge 24) m t.mem →
      Parsed limit x.bytes (t.regs 10) (t.regs 11) → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc, sp.trans eq.symm, g⟩ (by rw [upper, eq]; exact spent)
      value
  obtain ⟨read, write, align⟩ := e.under deep rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 64 := by simpa using write.field 0 64 (by decide)
  have size := seen.2.2.1
  refine .block (openNumber (code.now e.frame) code.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact bound) write' align len (by omega) four most lax)
    fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, regs0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 regs0 mem0
  have b0 : Body G f 0 48 8 [] m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) e (by decide) deep rfl
      (List.forall_mem_nil _) rfl rfl
  have fr0 := b0.stage.frame
  have link0 := b0.words.get (off := 0) rfl
  rw [show f + word 0 = f from BitVec.add_zero _] at link0
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using fr0.load (off := 0) (by dsimp only; omega) rfl
  by_cases long : limit < x.bytes.length
  · rw [ite_eq_left long] at pc0
    subst pc0
    obtain ⟨text, run⟩ := tooLong (r := r0) (code.now fr0) code.1 sp0 write' align
    refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, type1, value1, mem1⟩ => ?_
    dsimp only at pc1 link1 sp1 g1 type1 value1 mem1
    subst pc1
    have b1 : Body G f 0 48 8 [] m 0 [(0, r 1)] m1 := by
      rw [mem1]
      exact b0.puts (st := [(24, 8, 19), (32, 8, text), (40, 8, 53)]) (by decide) rfl rfl
    refine b1.box box link1 (by decide) sp1 type1 value1 rfl (by decide) rfl (by decide)
      (by decide) (by omega) fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 _ => ?_
    dsimp only at pc2 sp2 g2 b2
    subst pc2
    have fr2 := b2.stage.frame
    have link2 := b2.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at link2
    refine .block (OpCheckSig.returns_arrive (leaveError (r := r2) (code.now fr2) code.1 sp2 link2
      even load)) fun t ⟨pc, sp, g, err, mem⟩ => k t pc sp (g.trans (g2.trans (g1.trans g0))) ?_
        (parsed_none long (by rw [err]; decide))
    rw [mem]
    simpa using b2.spent
  rw [ite_eq_right long] at pc0
  have cheap : GoSpent G.H (f + word 48) [(f + word 56, 8)] (G.H.charge 24) m m0 :=
    b0.spent.wider (fun _ h => h) (Nat.zero_le _)
  by_cases empty : x.bytes.length = 0
  · rw [ite_eq_left empty] at pc0
    subst pc0
    refine .block (OpCheckSig.returns_arrive (emptyNumber (r := r0) (code.now fr0) code.1 sp0 link0
      even load)) fun t ⟨pc, sp, g, value, err, mem⟩ => k t pc sp (g.trans g0) (mem ▸ cheap)
        (parsed_some (by omega) ⟨?_, err⟩)
    rw [value, List.eq_nil_of_length_eq_zero empty]
    rfl
  rw [ite_eq_right empty] at pc0
  subst pc0
  obtain ⟨five, six, seven, ten, eleven⟩ := regs0 (by omega) empty
  have shown : Shown G.p m0 x.ptr x.bytes := fun i lt => by
    refine ⟨(seen.1.2 i lt).1, ?_⟩
    have own := (seen.1.2 i lt).2
    exact ((fr0.same _ own).trans (e.frame.same _ own).symm).trans (seen.2.1 i lt)
  exact .block (collect (r := r0) (code.now fr0) code.1 shown (by omega) empty (five.trans ptr) six
    seven (ten.trans ptr) eleven sp0 link0 even load) fun t ⟨pc, sp, g, value, err, mem⟩ =>
      k t pc sp (g.trans g0) (mem ▸ cheap) (parsed_some (by omega) ⟨value, err⟩)

end BtcLean.Impl.ISA.RV64
