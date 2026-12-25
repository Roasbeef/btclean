import BtcLean.Impl.ISA.RV64.ProgramRun
import BtcLean.Impl.ISA.RV64.ScriptProgramList
import BtcLean.Impl.ISA.RV64.ScriptProgramSizes

/-!
  # verifyWitnessProgram of btcd for a script hash on RV64

  This joins the blocks of the function with its calls. The program has
  version zero and 32 bytes. The last item of the witness is a script that
  parses and has at most 10000 bytes, and each other item has at most 520
  bytes.

  Checked claims:
  * If the program is the SHA-256 digest of the script, every run returns nil.
  * The third script of the engine is then the witness script, and the stack
    holds the headers of the items below it.
  * The other fields of the engine and the inputs of the caller are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify VerifyTools)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {g S sp link vm main wit cap pair q len room arr prog : Word} {D d e k n : Nat} {m u : Memory}
  {s : State} {script : List UInt8} {size : Nat → Nat}

/-- Every run from the return of setStack reads the new stack once and returns
nil. -/
theorem checkScript (h : ListedScript p H sp g d I vm main wit pair q len room arr n m u s)
    (tools : VerifyTools p lib H I m e)
    (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 m)
    (align : vm.toNat % 8 = 0)
    (items : GoOwned p H ⟨sp, d, 424⟩ I main
      (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (deep : 40 ≤ d)
    (list : GoOwned p H ⟨sp, d, 424⟩ I arr 96 s.mem)
    (gaps : DisjointRead arr 96 vm 440 ∧ DisjointRead arr 96 main (24 * 1003))
    (known : readLE m (sp + word 392) 8 = vm ∧ readLE m (sp + word 0) 8 = link)
    (even : link &&& ~~~1 = link)
    (program : readLE m (vm + word 392) 8 = prog) (some_ : prog ≠ 0)
    (version : readLE m (vm + word 384) 8 = 0) (stack : readLE m (vm + word 288) 8 = main)
    (less : n ≤ 1000)
    (sizes : ∀ j, j < n → readLE m (wit + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < n → size j ≤ 520) (left : H.charge (24 * n) ≤ H.room s.mem)
    (next : ∀ t, t.pc = link → t.regs 2 = sp + 384 → t.regs 27 = g → t.regs 10 = 0 →
      H.Grown (H.charge (24 * n)) s.mem t.mem →
      (∀ x, ((I x ∨ Inner vm 440 x) ∨ Inner main (24 * 1003) x) ∨ Inner arr 96 x →
        t.mem x = s.mem x) →
      readLE t.mem (sp + word 384) 8 = readLE s.mem (sp + word 384) 8 → Served p lib post t) :
    Served p lib post s := by
  have back := h.back
  have f := back.frame
  obtain ⟨pc, r1, m1⟩ := s
  obtain ⟨at1, sp1, g1⟩ : pc = verify + 850 ∧ r1 2 = sp ∧ r1 27 = g :=
    ⟨back.pc, back.stack, back.thread⟩
  subst pc
  have grown := h.grown
  have own1 := own.after grown
  have items1 := items.after grown
  have code := tools.code
  refine .block (stackScript (code.now f) code.1 (f.held.base f.held.read) f.aligned own.read align
    sp1 ((h.slot 392 (by decide) (by decide)).trans known.1)
    ((h.field 392 8 (by decide) (by decide) (by decide)).trans program) some_
    ((h.field 384 8 (by decide) (by decide) (by decide)).trans version)) ?_
  rintro ⟨pc, r2, m2⟩ ⟨at2, link2, sp2, g2, arg, mem⟩
  dsimp only at at2 link2 sp2 g2 arg mem
  subst pc mem
  -- All objects are inputs of getStack.
  have fa := f.rebase.fix own1
  have fb := fa.fix (items1.beside apart)
  have fc := fb.fix ((list.beside gaps.1).beside gaps.2)
  have toolsC : VerifyTools p lib H (fun x => ((I x ∨ Inner vm 440 x) ∨
      Inner main (24 * 1003) x) ∨ Inner arr 96 x) m2 e :=
    tools.carry (fun _ h => .inl (.inl (.inl h))) f.same
  have engine (off n : Nat) (fits : off + n ≤ 440) : Span (fun x => ((I x ∨
      Inner vm 440 x) ∨ Inner main (24 * 1003) x) ∨ Inner arr 96 x) (vm + word off) n :=
    (ScriptHash.inner own.read.1 fits).mono fun _ h => .inl (.inl h)
  have rows : Span (fun x => ((I x ∨ Inner vm 440 x) ∨
      Inner main (24 * 1003) x) ∨ Inner arr 96 x) main (24 * n) := by
    have h := ScriptHash.inner (I := fun x => I x ∨ Inner vm 440 x) (off := 0)
      (size := 24 * n) items.read.1 (by omega)
    rw [show main + word 0 = main from BitVec.add_zero _] at h
    exact h.mono fun _ => .inl
  have head : readLE m2 (vm + word 288) 8 = main :=
    (h.field 288 8 (by decide) (by decide) (by decide)).trans stack
  refine getStack_run toolsC.makes (fc.enter (d := d) (top := 16) le_rfl
    (by dsimp only; omega)) (by dsimp only; omega) le_rfl toolsC.get toolsC.makeJump toolsC.make
    toolsC.desc toolsC.barrier ⟨engine 288 24 (by decide), own.read.field 288 24 (by decide), ?_⟩
    ⟨head, back.count⟩ (by omega) ⟨rows, front items.read (by omega), mainAligned⟩ sp2
    (g2.trans g1) arg (by rw [link2]; decide) left ?_
  · have := own.read.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rintro ⟨pc, r3, w⟩ got
  have at3 := got.pc.trans link2
  have copy := got.copy
  have wide := got.size
  have sp3 := got.stack
  have g3 := got.thread
  dsimp only at at3 copy wide sp3 g3
  subst pc
  have fw := GoFrame.stepped (fc.enter (d := d) (top := 16) le_rfl (by dsimp only; omega))
    copy.step
  have placed (j : Nat) (lt : j < n) : readLE w (r3 10 + word (24 * j) + 8) 8 =
      readLE m (wit + word (24 * j) + 8) 8 :=
    (copy.copied j lt 8 (by simp)).trans (back.placed j lt 8 (by simp))
  refine .block (sizesAll (link := link) (size := size)
    (fw.mapped toolsC.code.2.1 toolsC.code.2.2) code.1 (f.held.base f.held.read) f.aligned
    copy.read.1 copy.read.2 less sp3 ?_ even ⟨rfl, wide.1⟩
    (fun j lt => (placed j lt).trans (sizes j lt)) small)
    fun t ⟨at4, sp4, g4, nil, mem⟩ => ?_
  · have base := h.slot 0 (by decide) (by decide)
    simp only [word, BitVec.add_zero] at base known
    exact copy.link.trans (base.trans known.2)
  refine next t at4 sp4 (g4.trans g3) nil
    (by rw [mem]; exact copy.step.grown) (fun x one => ?_) ?_
  · rw [mem]
    exact fw.same x one
  rw [mem]
  exact ScriptHash.frameKept (a := ⟨sp, d, 424⟩) (low := 16) f.rebase copy.step (by decide)
    (by dsimp only; decide)

/-- The room that the function takes from the heap. -/
def scriptCost (H : GoHeap) (n : Nat) : Nat := H.charge 96 + H.charge (24 * n)

/-- The state after verifyWitnessProgram for a script hash. -/
structure InstalledScript (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word)
  (I : Word → Prop)
    (vm main wit pair q len room arr link : Word) (n : Nat) (m : Memory) (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil. -/
  nil : t.regs 10 = 0
  /-- The frame of the caller, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- The return address that the caller saved is unchanged. -/
  outer : readLE t.mem a.sp 8 = readLE m a.sp 8
  /-- The heap that was spent. -/
  grown : H.Grown (scriptCost H n) m t.mem
  /-- The new script list. -/
  list : GoOwned p H a I arr 96 t.mem ∧ arr.toNat % 8 = 0 ∧ DisjointRead arr 96 vm 440 ∧
    DisjointRead arr 96 main (24 * 1003)
  /-- The header of the script list. -/
  header : readLE t.mem (vm + word 128) 8 = arr ∧ readLE t.mem (vm + word 136) 8 = 3 ∧
    readLE t.mem (vm + word 144) 8 = 4
  /-- The third script. -/
  last : readLE t.mem (arr + word 48) 8 = q ∧ readLE t.mem (arr + word 56) 8 = len ∧
    readLE t.mem (arr + word 64) 8 = room
  /-- The first two headers are the old ones. -/
  old : ∀ i, i < 48 → t.mem (arr + word i) = m (pair + word i)
  /-- The number of items on the stack. -/
  count : readLE t.mem (vm + word 296) 8 = word n
  /-- They have the headers of the witness. -/
  placed : Placed m t.mem main wit n
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 128 ∨ 152 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k

/-- An object reads the same if its bytes are unchanged. -/
private theorem kept_read {b : Word} {off n size : Nat} {heap : Memory}
    (same : ∀ x, Inner b size x → heap x = m x) (wide : b.toNat + size ≤ 2 ^ 64)
    (fits : off + n ≤ size) : readLE heap (b + word off) n = readLE m (b + word off) n := by
  refine Taproot.read_kept (P := Inner b size) same ?_
  exact ((ScriptHash.inner (I := fun _ => False) wide fits).mono fun _ h => h.elim False.elim id)

/-- Every run of verifyWitnessProgram for a version-zero script hash returns
nil if the last item hashes to the program, parses and has at most 10000
bytes, and each other item has at most 520 bytes. -/
theorem scriptRun (tools : ScriptTools p lib H I s.mem e) (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 s.mem) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H ⟨S, D, 40⟩ I main (24 * 1003) s.mem) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 712 ≤ D ∧ e + 384 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (args : s.regs 10 = vm ∧ s.regs 11 = wit ∧ s.regs 12 = word (n + 1) ∧ s.regs 13 = cap)
    (less : n ≤ 1000)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 0)
    (plain : readLE s.mem (vm + 80) 2 = 0)
    (input : Span I prog 32 ∧ Span p.readable prog 32)
    (scripts : readLE s.mem (vm + 128) 8 = pair ∧ readLE s.mem (vm + 136) 8 = 2 ∧
      readLE s.mem (vm + 144) 8 = 2) (array : Span I pair 48 ∧ Span p.readable pair 48)
    (saved : NewEngine.SliceAt s.mem (vm + 288) main (word k) 1003) (one : 0 < k) (few : k ≤ 1000)
    (witness : Span I wit (24 * (n + 1)) ∧ Span p.readable wit (24 * (n + 1)) ∧ wit.toNat % 8 = 0)
    (sizes : ∀ j, j < n → readLE s.mem (wit + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < n → size j ≤ 520)
    (header : readLE s.mem (wit + word (24 * n)) 8 = q ∧
      readLE s.mem (wit + word (24 * n) + 8) 8 = word script.length ∧
      readLE s.mem (wit + word (24 * n) + 16) 8 = room) (short : script.length ≤ 10000)
    (space : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (body : Span I q script.length ∧ Span p.readable q script.length)
    (contents : Stored q script s.mem) (valid : Spend.Parses script)
    (hash : ShaReply.argument s.mem prog 32 = Sha256.sha256 script)
    (left : scriptCost H n ≤ H.room s.mem) :
    Served p lib (fun t => ∃ arr, InstalledScript p H ⟨S, D, 40⟩ g I vm main wit pair q
      (word script.length) room arr link n s.mem t) s := by
  unfold scriptCost at left
  obtain ⟨a10, a11, a12, a13⟩ := args
  have rowAligned : (wit + word (24 * n)).toNat % 8 = 0 := by
    have := witness.2.2
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine askScript tools pc f cached own align deep stack thread ret a10 a11 a12 less a13 program
    some_ version plain input ⟨witness.1.field (24 * n) 24 (by omega),
      witness.2.1.field (24 * n) 24 (by omega), rowAligned⟩ header short space body contents valid
    hash scripts fun t ask => ?_
  have grown1 := ask.grown
  have same1 := ask.same
  have f1 := f.grow grown1 fun x mem => same1 x (.inl mem)
  have own1 := own.after grown1
  have items1 := items.after grown1
  have seat {o : Word} {n : Nat} {m : Memory} {J : Word → Prop}
      (h : GoOwned p H ⟨S, D, 40⟩ J o n m) (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem m) :
      GoOwned p H ⟨S - word 384, D - 384, 424⟩ J o n m :=
    h.callee (k := 384) (d := D - 384) (top := 424) f (by dsimp only; omega)
      (by dsimp only; omega)
  have tools1 : VerifyTools p lib H I t.mem e :=
    tools.base.carry (fun _ h => h) fun x mem => same1 x (.inl mem)
  have read1 {b : Word} {n : Nat} (span : Span I b n) : readLE t.mem b n = readLE s.mem b n :=
    f1.read span
  have field1 (off n : Nat) (fits : off + n ≤ 440) :
      readLE t.mem (vm + word off) n = readLE s.mem (vm + word off) n :=
    kept_read (fun x mem => same1 x (.inr mem)) own.read.1 fits
  have stack1 : NewEngine.SliceAt t.mem (vm + 288) main (word k) 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc] at saved ⊢
    have s0 := field1 288 8 (by decide)
    have s1 := field1 296 8 (by decide)
    have s2 := field1 304 8 (by decide)
    refine ⟨?_, s1.trans saved.2.1, s2.trans saved.2.2⟩
    exact s0.trans saved.1
  have room1 := grown1.room
  have lower : Span I wit (24 * n) := front witness.1 (by omega)
  refine listScript ask tools1 (seat own1 f1) align (seat items1 f1) mainAligned apart (by omega)
    stack1 one few less array ⟨lower, front witness.2.1 (by omega), witness.2.2⟩ (by omega)
    fun u arr v listed => ?_
  have back := listed.back
  have grown2 := listed.grown
  have room2 := grown2.room
  have f2 : GoFrame p H ⟨S, D, 40⟩ g I t.mem t.mem := f1.rebase
  have list := GoOwned.fresh f2 listed.access.1 listed.access.2.1 listed.fresh.1 listed.fresh.2
  have gap3 := own1.miss listed.fresh.1
  have gap4 := items1.miss listed.fresh.1
  refine checkScript listed tools1 (seat own1 f1) align (seat items1 f1) mainAligned apart
    (by omega) (seat list (f1.grow grown2 back.frame.same)) ⟨gap3, gap4⟩
    ⟨ask.holds (392, 8, vm) (by simp), ask.holds (0, 8, link) (by simp)⟩
    even ((field1 392 8 (by decide)).trans program.1) some_
    ((field1 384 8 (by decide)).trans version)
    ((field1 288 8 (by decide)).trans ?_) less (size := size) (fun j lt => ?_) small (by omega)
    fun w pcW spW gW nil grown3 same3 outer3 => ?_
  · simp only [NewEngine.SliceAt, BitVec.add_assoc] at saved
    exact saved.1
  · have h := read1 (witness.1.field (24 * j + 8) 8 (by omega))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h.trans (sizes j lt)
  have total : H.Grown (scriptCost H n) s.mem w.mem := by
    simpa [scriptCost] using (grown1.trans grown2).trans grown3
  have sameI : ∀ x, I x → w.mem x = s.mem x := fun x mem =>
    (same3 x (.inl (.inl (.inl mem)))).trans
      ((back.frame.same x mem).trans (same1 x (.inl mem)))
  have engine (off n : Nat) (fits : off + n ≤ 440) :
      readLE w.mem (vm + word off) n = readLE u.mem (vm + word off) n :=
    kept_read (fun x mem => same3 x (.inl (.inl (.inr mem)))) own.read.1 fits
  have rows (off n : Nat) (fits : off + n ≤ 24 * 1003) :
      readLE w.mem (main + word off) n = readLE u.mem (main + word off) n :=
    kept_read (fun x mem => same3 x (.inl (.inr mem))) items.read.1 fits
  have heads (off n : Nat) (fits : off + n ≤ 96) :
      readLE w.mem (arr + word off) n = readLE u.mem (arr + word off) n :=
    kept_read (fun x mem => same3 x (.inr mem)) list.read.1 fits
  have within {b : Word} {n i : Nat} (hi : i < n) (small : n ≤ 2 ^ 64) :
      Inner b n (b + word i) := by
    change (b + word i - b).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  refine .done ⟨arr, pcW, ?_, gW, nil, f.grow total sameI, ?_, total,
    ⟨list.after grown3, listed.access.2.2, gap3, gap4⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun i hi => ?_, ?_, fun j lt x mem => ?_, fun off n fits x1 x2 => ?_⟩
  · exact spW.trans (BitVec.sub_add_cancel _ _)
  · have h := outer3.trans ((listed.slot 384 (by decide) (by decide)).trans ask.outer)
    rwa [show S - word 384 + word 384 = S from BitVec.sub_add_cancel _ _] at h
  · exact (engine 128 8 (by decide)).trans back.list.1
  · exact (engine 136 8 (by decide)).trans back.list.2.1
  · exact (engine 144 8 (by decide)).trans back.list.2.2
  · exact (heads 48 8 (by decide)).trans back.last.1
  · exact (heads 56 8 (by decide)).trans back.last.2.1
  · exact (heads 64 8 (by decide)).trans back.last.2.2
  · exact (same3 _ (.inr (within (by omega) (by decide)))).trans
      ((listed.old i hi).trans (same1 _ (.inl (array.1.2 i hi))))
  · have h := back.count
    rw [BitVec.add_assoc] at h
    exact (engine 296 8 (by decide)).trans h
  · obtain ⟨fits, -, eq⟩ := small_x mem
    have e (b : Word) : b + word (24 * j) + x = b + word (24 * j + x.toNat) := by
      conv_lhs => rw [eq]
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    have h := back.placed j lt x mem
    rw [e, e] at h ⊢
    exact (rows _ 8 (by omega)).trans (h.trans (read1 (lower.field _ 8 (by omega))))
  exact (engine off n fits).trans ((listed.field off n fits x1 x2).trans (field1 off n fits))

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
