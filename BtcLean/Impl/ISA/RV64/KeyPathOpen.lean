import BtcLean.Impl.ISA.RV64.KeyPathCarry
import BtcLean.Impl.ISA.RV64.KeyPathFill
import BtcLean.Impl.ISA.RV64.ProgramRun

/-!
  # verifyWitnessProgram makes the Taproot data of the engine on RV64

  This joins the entry of the function with the allocation and with the
  stores to the new object.

  Checked claims:
  * For each witness that is not empty, every run gets a new object and stores
    it in the engine. The items without the annex are left.
  * The inputs of the caller and the other fields of the engine are
    unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools ReadyIn)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessScriptHash (entered)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {g S link vm wit cap prog data len room : Word} {D depth e fee most n k : Nat} {s : State}

/-- The state after the stores to the new object. The inputs now include the
engine and the object. -/
structure Filled (p : Permissions) (H : GoHeap) (S g : Word) (D : Nat) (I : Word → Prop)
    (vm o wit cap link : Word) (k n : Nat)
    (m : Memory) (t : State) : Prop where
  /-- The function is before the count of the items. -/
  pc : t.pc = verify + 2096
  /-- The stack pointer of the function. -/
  stack : t.regs 2 = S - word 384
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The engine, the number of items without the annex, the table of items and
  the size of a header. -/
  args : t.regs 5 = vm ∧ t.regs 12 = word k ∧ t.regs 22 = wit ∧ t.regs 7 = 24
  /-- The frame of the function. -/
  frame : GoFrame p H ⟨S - word 384, D - 384, 424⟩ g
    (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) t.mem t.mem
  /-- The assertion cache is valid. -/
  cached : writerAssert.Cached p H t.mem
  /-- The heap that was spent. -/
  grown : H.Grown (H.charge 72) m t.mem
  /-- The inputs and the lower fields of the engine are unchanged. -/
  same : ∀ x, Wide I vm x → t.mem x = m x
  /-- The last field of the engine is unchanged. -/
  final : ∀ off k, 432 ≤ off → off + k ≤ 440 →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The new object. -/
  new : GoOwned p H ⟨S - word 384, D - 384, 424⟩ I o 72 t.mem
  /-- It is aligned, is not at address zero and lies outside the engine. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- The contents of the object. -/
  data : TapData m wit n k (witnessBudget m wit n) o t.mem
  /-- The saved words of the frame, and the return address of the caller. -/
  slots : readLE t.mem (S - word 384 + 392) 8 = vm ∧ readLE t.mem (S - word 384) 8 = link ∧
    readLE t.mem (S - word 384 + word 384) 8 = readLE m (S - word 384 + word 384) 8
  /-- The saved slice of the witness. -/
  table : readLE t.mem (S - word 384 + 400) 8 = wit ∧ readLE t.mem (S - word 384 + 416) 8 = cap

/-- Every run reaches the count of the items with the new object in the
engine. -/
theorem contextRun
    (code : Linked p (Wide I vm) s.mem (verify, btcdRV64VerifyWitnessProgram))
    (tools : BuildTools p lib H depth (Wide I vm) s.mem e fee most) (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 s.mem) (align : vm.toNat % 8 = 0)
    (deep : e + 384 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link)
    (args : s.regs 10 = vm ∧ s.regs 11 = wit ∧ s.regs 12 = word n ∧ s.regs 13 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 1)
    (plain : readLE s.mem (vm + 82) 1 = 0) (active : readLE s.mem vm 4 &&& 65536 ≠ 0)
    (rows : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n))
    (rowsAligned : wit.toNat % 8 = 0)
    (some' : 0 < n) (last : Kept p I s.mem vm wit n k data len room)
    (left : H.charge 72 ≤ H.room s.mem)
    (next : ∀ t o, Filled p H S g D I vm o wit cap link k n s.mem t → Served p lib post t) :
    Served p lib post s := by
  obtain ⟨a10, a11, a12, a13⟩ := args
  have few : 0 < n ∧ n < 2 ^ 60 := ⟨some', by have := rows.1; omega⟩
  have fv := f.fix own
  have more : ∀ x, Wide I vm x → I x ∨ Inner vm 440 x := fun _ mem =>
    mem.imp_right fun h => Nat.lt_trans h (by decide)
  have codeV := code.move more fun _ _ => rfl
  have start : GoLocals writerAssert p H ⟨S, D, 40⟩ g (fun x => I x ∨ Inner vm 440 x) s.mem s.mem
      [(8, 32)] [] 0 s.mem := ⟨fv, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have input : Span (fun x => I x ∨ Inner vm 440 x) vm 440 := by
    have h := inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
    rwa [show vm + word 0 = vm from BitVec.add_zero _] at h
  refine .block (keyEnter codeV start (by omega) pc stack thread ret a10 a11 a12 few a13 own.read
    align input program some_ version plain active) fun t ⟨ht, t5, t8, t11, t12, t6⟩ => ?_
  refine .block (from_pc ht.pc (lengthsLoop (codeV.now ht.locals.frame) code.1
    (rows.mono fun _ h => h.1) rowsAligned few.2 n 0 t.regs (by omega) t5 t8
    (t11.trans (BitVec.add_zero _).symm) t12 (t6.trans (BitVec.add_zero _).symm)))
    fun u ⟨upc, u2, u27, um, u6⟩ => ?_
  have hu := ht.goto (b := verify + 1904) ⟨upc, u2.trans ht.stack, u27.trans ht.thread⟩ um
  have sum : u.regs 6 = prefixWord (word n) + rowsWeight s.mem wit n := by
    have row (j : Nat) (lt : j < n) :
        Span (fun x => I x ∨ Inner vm 440 x) (wit + word (24 * j)) 24 :=
      (rows.mono fun _ h => more _ h.2).field (24 * j) 24 (by omega)
    rw [u6, rowsWeight_kept fun j lt => ht.locals.frame.read ((row j lt).field 8 8 (by decide))]
  refine .block (keyObject codeV hu (of_decide_eq_true rfl)) fun v ⟨hv, v1, v10⟩ => ?_
  have base := tools.verify.hash
  refine hv.make (fun t mem => (base.texts t mem).move more fun _ _ => rfl) .context
    ⟨(base.types .context).1, (base.types .context).2.1.mono more, (base.types .context).2.2⟩
    base.makes (by omega) v1 (by decide) v10 (of_decide_eq_true rfl)
    (by simpa [GoType.size] using left) (fun w o w10 lined fresh free zero effect hw => ?_)
  replace lined := lined (by decide)
  obtain ⟨new, -⟩ := fresh _ (List.mem_singleton_self _)
  change GoOwned p H _ _ o 72 w.mem at new
  have fw := hw.locals.frame
  have grown : H.Grown (H.charge 72) s.mem w.mem := by
    simpa [GoType.size] using hw.locals.effect.grown
  have grownV := hv.locals.effect.grown
  have f1 : GoFrame p H ⟨S - word 384, D - 384, 424⟩ g I w.mem w.mem :=
    (f.grow grown fun x mem => fw.same x (.inl mem)).rebase.callee (k := 384) (d := D - 384)
      (top := 424) (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have fc : GoFrame p H ((⟨S, D, 40⟩ : StackArea).callee 384 (D - 384) 424) g I s.mem s.mem :=
    f.callee (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have own1 : GoOwned p H ⟨S - word 384, D - 384, 424⟩ I vm 440 w.mem :=
    (own.callee f (k := 384) (d := D - 384) (top := 424) (by dsimp only; omega)
      (by dsimp only; omega)).after grown
  have new1 : GoOwned p H ⟨S - word 384, D - 384, 424⟩ I o 72 w.mem :=
    { new with apart := fun x mem => new.apart x (.inl mem) }
  have apart : DisjointRead o 72 vm 440 :=
    (own.after grownV).miss (l := 72) (b := o) free
  have placed : o ≠ 0 := fun zero => free 0 (by decide) (by
    rw [zero]
    exact H.nil _)
  have wide : ∀ x, Wide I vm x → w.mem x = s.mem x := fun x mem =>
    fw.same x (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have keep {b : Word} {k : Nat} (span : Span (Wide I vm) b k) :
      readLE w.mem b k = readLE s.mem b k := Taproot.read_kept wide span
  have rows1 : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n) :=
    rows
  have slot (q : Nat × Nat × Word) (mem : q ∈ entered link vm wit (word n) cap) :=
    hw.know q (.tail _ mem)
  have last1 := last.move (m' := w.mem) (rows1.mono fun _ h => h.2) keep
  refine .block (from_pc hw.pc (fillRun (data := data) (len := len) (cap := room)
    (code.move (fun _ => id) wide)
    (tools.carry (less := e) (fun _ => id) wide le_rfl).verify.quiet
    f1 own1 align new1 lined apart hw.stack w10
    ⟨slot (392, 8, vm) (by simp), slot (400, 8, wit) (by simp), slot (408, 8, word n) (by simp)⟩
    rows1 rowsAligned last1 zero))
    fun x ⟨xpc, x2, x27, x5, x12, x22, x7, ch, held, data⟩ => ?_
  have e1 : GoEffect p writerAssert H (S - word 384) (written vm o) 0 w.mem x.mem := by
    refine .changes ch fun y mine q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact new1.records mine
    have h := own1.records mine
    dsimp only
    bv_omega
  have f2 : GoFrame p H ⟨S - word 384, D - 384, 424⟩ g I w.mem x.mem :=
    f1.after e1 fun y mem q one => by
      have h := clearInput own1 new1 (b := y) (k := 1)
        ⟨by have := y.isLt; omega, fun j hj => by
          obtain rfl : j = 0 := by omega
          simpa using mem⟩ q one 0 (by decide)
      simpa using h
  have size : readLE w.mem (S - word 384 + 148) 4 = witnessBudget s.mem wit n := by
    refine (hw.know (148, 4, _) (.head _)).trans ?_
    rw [sum]
    rfl
  rw [size] at data
  have own2 := own1.after e1.grown
  have new2 := new1.after e1.grown
  have tail (off : Nat) (fits : off + 8 ≤ 424) :
      readLE x.mem (S - word 384 + word off) 8 = readLE w.mem (S - word 384 + word off) 8 :=
    ch.read (clearSlot f1 own1 new1 fits)
  refine next x o ⟨xpc, x2, x27.trans hw.thread, ⟨x5, x12, x22, x7⟩,
    (f2.rebase.fix own2).fix (new2.beside apart), e1.cached hw.locals.cached,
    by simpa using grown.trans e1.grown, fun y mem => ?_, fun off k low high => ?_, new2,
    ⟨lined, placed, apart⟩, held, data.rows fun off fits two => (keep ((lastRow_span (rows1.mono
      fun _ h => h.2) (by omega)).field off 8 fits)).symm,
      ⟨(tail 392 (by decide)).trans (slot (392, 8, vm) (by simp)), ?_,
      ?_⟩, (tail 400 (by decide)).trans (slot (400, 8, wit) (by simp)),
        (tail 416 (by decide)).trans (slot (416, 8, cap) (by simp))⟩
  · have h := clearWide own1 new1 apart (b := y) (k := 1)
      ⟨by have := y.isLt; omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using mem⟩
    have := ch.byte h (Nat.lt_succ_self 0)
    exact (by simpa [word] using this : x.mem y = w.mem y).trans (wide y mem)
  · refine (ch.read fun q mem => ?_).trans (Taproot.read_kept (fun y mem => fw.same y mem)
      (inner own.read.1 high))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact apart.field off k high
    intro i hi
    have := own.read.1
    dsimp only [word]
    bv_omega
  · have h := (tail 0 (by decide)).trans (slot (0, 8, link) (by simp))
    rwa [show S - word 384 + word 0 = S - word 384 from BitVec.add_zero _] at h
  refine (tail 384 (by decide)).trans (hw.locals.effect.read
    (fc.slot (off := 384) (k := 8) (show 392 ≤ 424 by decide))
    fun q mem => ?_)
  obtain ⟨b, area, rfl⟩ := List.mem_map.mp mem
  simp only [verifyArea, List.mem_cons, List.not_mem_nil, or_false] at area
  rcases area with rfl | rfl
  · exact fc.clear (off := 384) (k := 8) (l := 0) (n := 384) (.inl le_rfl)
      (show 392 ≤ 424 by decide) (show 384 ≤ 424 by decide)
  exact fc.clear (off := 384) (k := 8) (l := 392) (n := 32) (.inr le_rfl)
    (show 392 ≤ 424 by decide) (show 424 ≤ 424 by decide)

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
