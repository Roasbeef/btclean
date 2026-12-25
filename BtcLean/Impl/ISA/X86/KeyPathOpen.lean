import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ProgramAsk
import BtcLean.Impl.ISA.X86.KeyPathCarry
import BtcLean.Impl.ISA.X86.KeyPathFill

/-!
  # verifyWitnessProgram makes the Taproot data of the engine on x86-64

  This joins the entry of the function with the allocation and with the
  stores to the new object.

  Checked claims:
  * Every run gets a new object and stores it in the engine. It then has the
    number of items without the annex.
  * The inputs of the caller and the other fields of the engine are
    unchanged.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide written)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot (BuildTools)
open BtcLean.Impl.ISA.Taproot (itemSizes_kept read_kept witnessBudget)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The ranges that the caller sees changed: one field of the engine, and the
frame of the function with the slots for its arguments. -/
abbrev touched (vm sp : Word) : List (Word × Nat) :=
  [(vm + 424#64, 8), (sp, 384), (sp + word 392, 32)]

/-- The state after the stores to the new object. The inputs now include the
engine and the object. The slice `data`, `len`, `room` is the annex if there is one. -/
structure Filled (p : Permissions) (H : GoHeap) (sp g : Word) (d : Nat) (I : Word → Prop)
    (vm o wit cap link data len room : Word) (n k : Nat) (m : Memory) (t : State) : Prop where
  /-- The function is before the count of the items. -/
  run : Runs (verify + 2757) sp g t
  /-- The engine, the number of items without the annex, and the table of items. -/
  args : t.regs 9 = vm ∧ t.regs 1 = word k ∧ t.regs 13 = wit
  /-- The frame of the function. -/
  frame : GoFrame p H ⟨sp, d, 424⟩ g (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) t.mem t.mem
  /-- The assertion cache is valid. -/
  cached : writerAssert.Cached p H t.mem
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (touched vm sp) (H.charge 72) m t.mem
  /-- The inputs and the lower fields of the engine are unchanged. -/
  same : ∀ x, Wide I vm x → t.mem x = m x
  /-- The new object. -/
  new : GoOwned p H ⟨sp, d, 424⟩ I o 72 t.mem
  /-- It was free at the entry. -/
  free : ∀ i, i < 72 → ¬H.live m (o + word i)
  /-- It is aligned, is not at address zero and lies outside the engine. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- The saved engine and the return address. -/
  slots : readLE t.mem (sp + 392) 8 = vm ∧ readLE t.mem (sp + 384) 8 = link
  /-- The saved slice of the witness. -/
  table : readLE t.mem (sp + 400) 8 = wit ∧ readLE t.mem (sp + 416) 8 = cap
  /-- The contents of the object. -/
  made : Made t.mem o (witnessBudget m wit n &&& 0xffffffff) data len room n k

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {g sp link vm wit cap prog data len room : Word} {d depth e fee most n k : Nat} {s : State}

/-- Every run reaches the count of the items with the new object in the
engine. -/
theorem contextRun (code : Linked p I s.mem (verify, btcdAMD64VerifyWitnessProgram))
    (tools : BuildTools p lib H depth I s.mem e fee most) (run : Runs verify (sp + word 384) g s)
    (f : GoFrame p H ⟨sp, d, 424⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : Seat p H ⟨sp, d, 424⟩ I vm s.mem) (deep : 8 + e ≤ d)
    (ret : readLE s.mem (sp + 384) 8 = link)
    (args : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word n ∧ s.regs 7 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 1)
    (plain : readLE s.mem (vm + 82) 1 = 0) (active : readLE s.mem vm 4 &&& 65536 ≠ 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * n))
    (some' : 0 < n) (last : RV64.WitnessKeyPath.Kept p I s.mem vm wit n k data len room)
    (left : H.charge 72 ≤ H.room s.mem)
    (next : ∀ t o, Filled p H sp g d I vm o wit cap link data len room n k s.mem t →
      Served p lib post t) :
    Served p lib post s := by
  have user := tools.parse.user
  obtain ⟨a0, a3, a1, a7⟩ := args
  have few : 0 < n ∧ n < 2 ^ 60 := ⟨some', by have := rows.1; omega⟩
  have fv := own.fix f
  have more : ∀ x, I x → I x ∨ Inner vm 440 x := fun _ => .inl
  have codeV : Linked p (fun x => I x ∨ Inner vm 440 x) s.mem
      (verify, btcdAMD64VerifyWitnessProgram) := ⟨code.1, code.2.1.mono more, code.2.2⟩
  have start : InVerify p H sp g d (fun x => I x ∨ Inner vm 440 x) s.mem s.mem
      (Runs verify (sp + word 384) g) [(384, 8, link)] 0 s :=
    ⟨run, fv, .refl, List.forall_mem_singleton.mpr ret,
      List.forall_mem_singleton.mpr (by dsimp only; omega), cached⟩
  have input : Span (fun x => I x ∨ Inner vm 440 x) vm 440 := by
    have h := inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
    rwa [show vm + word 0 = vm from BitVec.add_zero _] at h
  refine .block (keyEnter user codeV start a0 a3 a1 a7) fun t ⟨ht, t0, t3, t1⟩ => ?_
  refine .block (keyRoute user codeV ht t0 own.read input program some_ version plain active)
    fun u ⟨hu, u3, u1⟩ => ?_
  refine .block (keyItems codeV hu (u3.trans t3) (u1.trans t1) few) fun v ⟨hv, v3, v8, v1, v2⟩ => ?_
  refine .block (from_pc hv.run.pc (lengthsLoop user (codeV.now hv.locals.frame) code.1
    (rows.mono fun _ h => h.1) few.2 n 0 v.regs v.flags v.fsBase (by omega)
    (v3.trans (BitVec.add_zero _).symm) v8 v1 (v2.trans (BitVec.add_zero _).symm)))
    fun w ⟨wpc, keep, w2, wm⟩ => ?_
  have hw := hv.goto (hv.run.next wpc keep) wm
  refine .block (keyObject user codeV hw (of_decide_eq_true rfl) (by omega))
    fun x ⟨hx, x0⟩ => ?_
  have base := tools.verify.hash
  refine hx.make (fun t mem => ⟨(base.texts t mem).1, (base.texts t mem).2.1.mono more,
      (base.texts t mem).2.2⟩) .context
    ⟨(base.types .context).1, (base.types .context).2.1.mono more, (base.types .context).2.2⟩
    base.makes deep x0 (of_decide_eq_true rfl) (by simpa [GoType.size] using left)
    (fun y o y0 lined fresh free zero effect hy => ?_)
  replace lined := lined (by decide)
  obtain ⟨new, -⟩ := fresh _ (List.mem_singleton_self _)
  change GoOwned p H _ _ o 72 y.mem at new
  have fw := hy.locals.frame
  have grown : H.Grown (H.charge 72) s.mem y.mem := by
    simpa [GoType.size] using hy.locals.effect.grown
  have grownX := hx.locals.effect.grown
  have f1 : GoFrame p H ⟨sp, d, 424⟩ g I y.mem y.mem :=
    (f.lifted grown fun x mem => fw.same x (.inl mem)).rebase
  have own1 : Seat p H ⟨sp, d, 424⟩ I vm y.mem := own.after grown
  have new1 : GoOwned p H ⟨sp, d, 424⟩ I o 72 y.mem :=
    { new with apart := fun x mem => new.apart x (.inl mem) }
  have apart : DisjointRead o 72 vm 440 := (own.after grownX).miss (l := 72) (b := o) free
  have placed : o ≠ 0 := fun zero => free 0 (by decide) (by
    rw [zero]
    exact H.nil _)
  have wide : ∀ x, Wide I vm x → y.mem x = s.mem x := fun x mem =>
    fw.same x (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have keep {b : Word} {k : Nat} (span : Span (Wide I vm) b k) :
      readLE y.mem b k = readLE s.mem b k := read_kept wide span
  have rows1 : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n) :=
    rows.mono fun _ h => ⟨h.1, .inl h.2⟩
  have slot (q : Nat × Nat × Word) (mem : q ∈ entered link vm wit (word n) cap) :=
    hy.locals.holds q (.tail _ mem)
  have saved : readLE y.mem (sp + 140) 4 = witnessBudget s.mem wit n &&& 0xffffffff := by
    refine (hy.locals.holds _ (.head _)).trans ?_
    rw [w2, witnessBudget, itemSizes_kept fun j lt => ?_]
    exact hv.locals.frame.read (((rows.field (24 * j) 24 (by omega)).field 8 8 (by decide)).mono
      fun _ h => .inl h.2)
  have last1 := last.move (m' := y.mem) (rows1.mono fun _ h => h.2) keep
  have ypc := hy.run.pc
  have quiet1 := (tools.carry (less := 8 + e) (fun _ => id) (fun x mem => wide x (.inl mem))
    le_rfl).verify.quiet
  have codeY : Linked p I y.mem (verify, btcdAMD64VerifyWitnessProgram) :=
    ⟨code.1, code.2.1, fun i hi => (wide _ (.inl (code.2.1.2 i hi))).trans (code.2.2 i hi)⟩
  refine .block (from_pc ypc (fillRun (data := data) (len := len) (cap := room) user
    codeY quiet1 f1 own1 new1 apart hy.run.stack y0
    ⟨slot (392, 8, vm) (by simp [entered]), slot (400, 8, wit) (by simp [entered]),
      slot (408, 8, word n) (by simp [entered])⟩ zero saved rows1 last1))
    fun z ⟨zpc, zk, z9, z1, z13, ch, held, made⟩ => ?_
  have e1 : GoEffect p writerAssert H sp (written vm o) 0 y.mem z.mem := by
    refine .changes ch fun y mine q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact new1.records mine
    have h := own1.slot.records mine
    dsimp only
    bv_omega
  have one {x : Word} {J : Word → Prop} (mem : J x) : Span J x 1 :=
    ⟨by have := x.isLt; omega, fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using mem⟩
  have f2 : GoFrame p H ⟨sp, d, 424⟩ g I y.mem z.mem :=
    f1.after e1 fun x mem q which => by
      simpa using clearInput own1 new1 (b := x) (k := 1) (one mem) q which 0 (by decide)
  have own2 := own1.after e1.grown
  have new2 := new1.after e1.grown
  have tail (off : Nat) (fits : off + 8 ≤ 424) :
      readLE z.mem (sp + word off) 8 = readLE y.mem (sp + word off) 8 :=
    ch.read (clearSlot f1 own1 new1 fits)
  have first : GoEffect p writerAssert H sp (touched vm sp) (H.charge 72) s.mem y.mem := by
    refine (hy.locals.effect.mono fun r mem => ?_).weaken (by simp [GoType.size])
    simp only [verifyArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 384), by simp, 0, rfl, le_rfl⟩
    exact ⟨_, by simp, .refl _⟩
  have second : GoEffect p writerAssert H sp ((o, 72) :: touched vm sp) 0 y.mem z.mem := by
    refine e1.mono fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., .refl _⟩
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), .refl _⟩
  have spare : ∀ i, i < 72 → ¬H.live s.mem (o + word i) :=
    fun i hi was => free i hi (grownX.live _ was)
  refine next z o ⟨hy.run.next zpc zk, ⟨z9, z1, z13⟩,
    (own2.fix f2.rebase).fix (new2.beside apart), e1.cached hy.locals.cached,
    first.absorb spare second, fun x mem => ?_, new2, spare,
    ⟨lined, placed, apart⟩, held,
    ⟨(tail 392 (by decide)).trans (slot (392, 8, vm) (by simp [entered])),
      (tail 384 (by decide)).trans (slot (384, 8, link) (by simp [entered]))⟩,
    ⟨(tail 400 (by decide)).trans (slot (400, 8, wit) (by simp [entered])),
      (tail 416 (by decide)).trans (slot (416, 8, cap) (by simp [entered]))⟩, made⟩
  have := ch.byte (clearWide own1 new1 apart (one mem)) (Nat.lt_succ_self 0)
  exact (by simpa [word] using this : z.mem x = y.mem x).trans (wide x mem)

end BtcLean.Impl.ISA.X86.WitnessKeyPath
