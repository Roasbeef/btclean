import BtcLean.Impl.ISA.RV64.ParseServed
import BtcLean.Impl.ISA.RV64.ProgramTools
import BtcLean.Impl.ISA.RV64.ProgramVerify

/-!
  # verifyWitnessProgram asks for a longer script list on RV64

  For a version-zero program of 20 bytes the function builds the key hash
  script, checks that it parses, and then calls growslice for the script list
  of the engine.

  Checked claims:
  * Every run reaches the entry of growslice with the old list as argument.
  * The key hash script is then in a new object, and the engine is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner parseRun)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I J : Word → Prop}
  {a : StackArea} {g S link vm wit cap prog room pair o b : Word} {D e n k : Nat}
  {start m heap : Memory} {s : State} {digest : List UInt8}

/-- The frame with fewer inputs. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.fewer (f : GoFrame p H a g I start m)
    (sub : ∀ x, J x → I x) (guard : Span J (g + 16) 8) : GoFrame p H a g J start m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, guard⟩
    off := fun x mem => f.off x (sub x mem)
    same := fun x mem => f.same x (sub x mem)
    safe := fun x mem => f.safe x (sub x mem) }

/-- An object that misses another one keeps clear of it as an input. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.beside (own : GoOwned p H a I o n m)
    (gap : DisjointRead o n b k) : GoOwned p H a (fun x => I x ∨ Inner b k x) o n m :=
  { own with
    apart := fun x mem => mem.elim (own.apart x) fun inside => by
      have h := gap _ inside
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h }

/-- The state at the call to growslice. -/
structure Asking (p : Permissions) (H : GoHeap) (sp g : Word) (d : Nat) (I : Word → Prop)
    (vm wit cap link pair o : Word) (digest : List UInt8) (m : Memory) (t : State) : Prop where
  /-- Execution is at the entry of growslice. -/
  pc : t.pc = btcdRV64GrowSliceBase
  /-- The return address. -/
  ret : t.regs 1 = verify + 168
  /-- The stack pointer. -/
  stack : t.regs 2 = sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The arguments ask for a list of three scripts. -/
  args : t.regs 10 = pair ∧ t.regs 11 = 3 ∧ t.regs 12 = 2 ∧ t.regs 13 = 1 ∧
    t.regs 14 = btcdRV64ByteSliceTypeBase
  /-- The frame, with the new script as an input. -/
  frame : GoFrame p H ⟨sp, d, 424⟩ g (fun x => I x ∨ Inner o 32 x) t.mem t.mem
  /-- The engine and the inputs are unchanged. -/
  same : ∀ x, I x ∨ Inner vm 440 x → t.mem x = m x
  /-- The heap that was spent. -/
  grown : H.Grown (payCost H) m t.mem
  /-- The object of the script can be read and written. -/
  access : Span p.readable o 32 ∧ Span p.writable o 32
  /-- It is new. -/
  fresh : (∀ i, i < 32 → ¬H.live m (o + word i)) ∧ ∀ i, i < 32 → H.live t.mem (o + word i)
  /-- It holds the key hash script. -/
  stored : Stored o (Script.payToPubKeyHashScript digest) t.mem
  /-- The known words of the frame. -/
  holds : ∀ q ∈ built link vm wit cap o, readLE t.mem (sp + word q.1) 8 = q.2.2
  /-- The return address that the caller saved is unchanged. -/
  outer : readLE t.mem (sp + word 384) 8 = readLE m (sp + word 384) 8

/-- Every run of verifyWitnessProgram for a key hash reaches the call to
growslice. -/
theorem askRun (tools : VerifyTools p lib H I s.mem e) (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 s.mem) (align : vm.toNat % 8 = 0)
    (deep : 712 ≤ D ∧ e + 528 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = 2) (more : s.regs 13 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 20 ∧
      readLE s.mem (vm + 408) 8 = room) (some_ : prog ≠ 0)
    (version : readLE s.mem (vm + 384) 8 = 0) (plain : readLE s.mem (vm + 80) 2 = 0)
    (length : digest.length = 20) (input : Span I prog 20 ∧ Span p.readable prog 20)
    (bytes : Stored prog digest s.mem)
    (scripts : readLE s.mem (vm + 128) 8 = pair ∧ readLE s.mem (vm + 136) 8 = 2 ∧
      readLE s.mem (vm + 144) 8 = 2)
    (left : payCost H ≤ H.room s.mem)
    (next : ∀ t o, Asking p H (S - word 384) g (D - 384) I vm wit cap link pair o digest s.mem t →
      Served p lib post t) : Served p lib post s := by
  have fJ := f.fix own
  have inside := ScriptHash.inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
  simp only [word, BitVec.add_zero] at inside
  have toolsJ : VerifyTools p lib H (fun x => I x ∨ Inner vm 440 x) s.mem e :=
    tools.carry (fun _ => .inl) fun _ _ => rfl
  have base : GoLocals writerAssert p H ⟨S, D, 40⟩ g (fun x => I x ∨ Inner vm 440 x) s.mem s.mem
      [(8, 32)] [] 0 s.mem := ⟨fJ, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (verifyEnter toolsJ.code base (by omega) pc stack thread ret engine list count more
    own.read align inside program some_ version) fun u ⟨hu, u1, u10, u11⟩ => ?_
  -- The key hash script.
  have grown := hu.locals.effect.grown.room
  have same : ∀ x, I x ∨ Inner vm 440 x → u.mem x = s.mem x := hu.locals.frame.same
  have calleeFrame : GoFrame p H ⟨u.regs 2, D - 384, 16⟩ (u.regs 27)
      (fun x => I x ∨ Inner vm 440 x) u.mem u.mem := by
    rw [hu.stack, hu.thread]
    exact (hu.locals.frame.enter (d := D - 384) (top := 16) le_rfl (by dsimp only; omega)).rebase
  refine (payRun (digest := digest) (toolsJ.pay.carry (fun _ h => h) same) hu.pc calleeFrame
    hu.locals.cached (by omega) (by rw [u1]; decide) u11 length (by
      rw [u10]
      exact ⟨input.1.mono fun _ => .inl, input.2⟩) (fun i hi => ?_) (by omega)).bind
    fun t ⟨back, t11, t12, t13, ⟨read, write, free, live⟩, held, effect⟩ => ?_
  · rw [u10]
    refine (same _ (.inl (input.1.2 i (by omega)))).trans (bytes i hi)
  have early := hu.locals.effect.grown
  have object : GoLocals.Fresh p H ⟨S - word 384, D - 384, 424⟩ (fun x => I x ∨ Inner vm 440 x)
      s.mem t.mem [(t.regs 10, 32)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨.fresh hu.locals.frame read write free live,
      fun i hi was => free i hi (early.live _ was)⟩
  have ht := hu.reply u1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [Nat.zero_add] at ht
  have size : (Script.payToPubKeyHashScript digest).length = 25 := Spend.keyHashLength length
  -- The parse check.
  refine Served.block (verifyParse (o := t.regs 10) toolsJ.code ht.restart t13 t11 t12 rfl own.read
    align inside plain) fun v ⟨hv, v1, v10, v11, v12, v13⟩ => ?_
  obtain ⟨object, kept⟩ := ht.keeps hv object (by decide)
  have held : Stored (t.regs 10) (Script.payToPubKeyHashScript digest) v.mem :=
    stored_of ((kept (Script.payToPubKeyHashScript digest).length (by omega) (by omega)).trans
      (ShaReply.reads rfl (by omega) held))
  have hv := ht.resume hv
  generalize t.regs 10 = o at *
  have owned : GoOwned p H ⟨S - word 384, D - 384, 424⟩ (fun x => I x ∨ Inner vm 440 x) o 32
      v.mem :=
    (object _ (List.mem_singleton_self _)).1
  have fv := hv.locals.frame.rebase.fix owned
  have sameV : ∀ x, I x ∨ Inner vm 440 x → v.mem x = s.mem x := hv.locals.frame.same
  have toolsV : VerifyTools p lib H (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 32 x) v.mem e :=
    toolsJ.carry (fun _ => .inl) sameV
  have script := ScriptHash.inner (I := fun x => I x ∨ Inner vm 440 x) (off := 0) (size := 25)
    owned.read.1 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero _] at script
  obtain ⟨pcV, rv, mv⟩ := v
  obtain rfl : pcV = btcdRV64CheckScriptParsesBase := hv.pc
  refine .block (parseRun (bytes := Script.payToPubKeyHashScript digest) fv (by dsimp only; omega)
    (by dsimp only; omega) toolsV.parser toolsV.next
    (toolsV.lookup (by rw [size]; exact SavedStack.front owned.read (by decide))) toolsV.barrier v1
    (by decide) hv.stack hv.thread v10 v11 (by rw [size]; exact v12) v13
    (by rw [size]; exact script) held (by rw [size]; decide)
    (by rw [size]; decide) (by decide) (Spend.keyHashParses length))
    fun w done => ?_
  -- The request for a longer list.
  have holdsW : ∀ q ∈ built link vm wit cap o,
      readLE w.mem (S - word 384 + word q.1) 8 = q.2.2 := by
    intro q mem
    have h := hv.locals.holds q mem
    simp only [built, passed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (done.slot _ (by dsimp only; decide) (by dsimp only; decide)).trans h
  have hw : InVerify p H (S - word 384) g (D - 384)
      (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 32 x) mv w.mem (verify + 128)
      (built link vm wit cap o) 0 w := by
    refine ⟨done.pc, done.stack, done.thread, done.frame, .refl, fun q mem => ?_, hv.locals.inside,
      hv.locals.cached.same fun x mine => done.outer x (fv.held.records x mine)⟩
    have h := holdsW q mem
    simp only [built, passed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  have reads (off k : Nat) (fits : off + k ≤ 440) :
      readLE mv (vm + word off) k = readLE s.mem (vm + word off) k :=
    hv.locals.frame.read (inside.field off k fits)
  refine .block (verifyGrow toolsV.code hw done.nil own.read align (inside.mono fun _ => .inl)
    ⟨(reads 128 8 (by decide)).trans scripts.1, (reads 136 8 (by decide)).trans scripts.2.1,
      (reads 144 8 (by decide)).trans scripts.2.2⟩)
    fun x ⟨hx, xm, x1, x10, x11, x12, x13, x14⟩ => ?_
  refine hx.hop (hopGrow toolsV.pay.growJump) fun y hy regs ym => ?_
  have mem : y.mem = w.mem := ym.trans xm
  refine next y o ⟨hy.pc, (regs 1 (by decide)).trans x1, hy.stack, hy.thread,
    ⟨(regs 10 (by decide)).trans x10, (regs 11 (by decide)).trans x11,
      (regs 12 (by decide)).trans x12, (regs 13 (by decide)).trans x13,
      (regs 14 (by decide)).trans x14⟩, ?_, fun x one => ?_, ?_, ⟨owned.read, owned.write⟩,
    ⟨(object _ (List.mem_singleton_self _)).2, fun i hi => ?_⟩, fun i hi => ?_, ?_, ?_⟩
  · exact hy.locals.frame.rebase.fewer (fun x => Or.imp_left .inl)
      (f.guard.2.2.mono fun _ => .inl)
  · rw [mem]
    exact (done.frame.same x (.inl one)).trans (sameV x one)
  · rw [mem]
    simpa using hv.locals.effect.grown.trans done.grown
  · rw [mem]
    exact done.grown.live _ (owned.safe.2 i hi).live
  · rw [mem, done.frame.same _ (script.2 i (by omega))]
    exact held i hi
  · rw [mem]
    exact holdsW
  rw [mem]
  refine (done.slot 384 (by decide) (by dsimp only; decide)).trans
    (hv.locals.effect.read (n := 8) ?_ ?_)
  · have low := StackArea.below_nat (sp := S) (k := 384) (by
      have := f.held.deep
      dsimp only at this
      omega)
    have h := f.used.area.field 0 8 (by dsimp only; decide)
    rw [show S + BitVec.ofNat 64 0 = S - word 384 + word 384 by
      rw [BitVec.sub_add_cancel]; exact BitVec.add_zero _] at h
    exact h.mono fun x safe => safe.deeper (by dsimp only at low ⊢; omega)
  intro q one i hi
  simp only [verifyArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    at one
  have wide := (hv.locals.frame.held.base hv.locals.frame.held.read).1
  dsimp only at wide
  rcases one with rfl | rfl <;> dsimp only <;>
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> omega

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
