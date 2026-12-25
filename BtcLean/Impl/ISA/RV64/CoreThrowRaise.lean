import BtcLean.Impl.ISA.RV64.CoreThrowCall
import BtcLean.Impl.ISA.RV64.CoreThrowDispose
import BtcLean.Impl.ISA.RV64.CoreThrowNumberCode
import BtcLean.Impl.ISA.RV64.CoreThrowUnwind
import BtcLean.Impl.ISA.RV64.CoreThrowing

/-!
  # The throw of the error on RV64

  Checked claims:
  * `numberRaised`: with a complete object the constructor of `CScriptNum`
    sets the class, releases the string and calls the runtime. Control goes
    to the catch block of EvalScript.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (ErrorText Slots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell q obj rep buf : Word} {mine : List (Word × Nat)} {k o : Nat}
  {g : Nat → Word} {v : State} {post : State → Prop}

/-- The stack that the error may change. -/
def throwSlots : List (Word × Nat) := [(18446744073709535232#64, 16464)]

/-- The stack that a function of the runtime uses if the constructor calls
it. -/
theorem throwRange_number (s : ThrowService) (short : s.depth = 4096) :
    throwRange s q = (q + 18446744073709547520#64, 4096) := by
  rw [throwRange, short, BitVec.sub_eq_add_neg]
  exact congrArg (fun a => (q + a, 4096)) (by decide)

/-- The two words of the object do not overlap. -/
private theorem fields (a : Word) : Apart (a, 8) (a + 8#64, 8) :=
  (Apart.behind (a := a) (k := 8) (n := 8) 8#64 (by simp) (by simp)).symm

/-- The object is complete except for its class. The constructor throws it. -/
theorem numberRaised (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (ses : Session p H lib S base cell) (frame : StackFrame S 16384 80 q) (mem : o ∈ numberCalls)
    (pc : v.pc = coreRV64ReadNumberBase + 326) (top : v.regs 2 = q) (r8 : v.regs 8 = q + 8#64)
    (r18 : v.regs 18 = obj) (held : ∀ j ∈ numberHeld, v.regs j = g j)
    (saves : Slots v.mem q (throwSaved g (coreRV64EvalScriptBase + word o)))
    (first : readLE v.mem (q + 8#64) 8 = buf) (cap : readLE v.mem (q + 24#64) 8 = 22)
    (error : ErrorText H v.mem obj rep 22) (level : obj.toNat % 16 = 0)
    (work : HeapWork H S base v.mem ((rep, 47) :: (buf, 23) :: (obj, 16) :: mine) k)
    (trail : HeapTrail H (spots q throwSlots) start v.mem [(rep, 47), (buf, 23), (obj, 16)])
    (next : ∀ v, CallSite (q + 80#64) g (coreRV64EvalScriptBase + 16880) v →
      F.raised v.mem (v.regs 10) → H.Keeps (spots q throwSlots) start v.mem →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post v := by
  have own : (obj, 16) ∈ (rep, 47) :: (buf, 23) :: (obj, 16) :: mine := by simp
  have awayO := work.away _ own
  obtain ⟨pc0, r, m⟩ := v
  dsimp only at *
  subst pc
  have head : Part (obj, 8) (obj, 16) := .head (by decide)
  have tail : Part (obj + 8#64, 8) (obj, 16) :=
    .at_ (s := (obj, 16)) 8#64 8 (show (8#64 : Word).toNat + 8 ≤ 16 by decide)
  have split : Apart (obj, 8) (obj + 8#64, 8) := fields obj
  -- the method table
  obtain ⟨x, path, pc7, link7, keep7, table7, arg7, same7⟩ := numberClass
    (helpers.work ses work) r8 r18 ⟨by omega, ses.writable work (r := (obj, 8))
      ⟨_, List.mem_cons_of_mem _ own, head⟩⟩
  have own7 := work.owned (r := (obj, 8)) ⟨_, List.mem_cons_of_mem _ own, head⟩
  have pair6 := List.pairwise_cons.mp work.apart
  have pair6' := List.pairwise_cons.mp pair6.2
  have textO : Apart (rep, 47) (obj, 16) := pair6.1 _ (by simp)
  have textB : Apart (rep, 47) (buf, 23) := pair6.1 _ (by simp)
  have bufO : Apart (buf, 23) (obj, 16) := pair6'.1 _ (by simp)
  have textS := work.away _ List.mem_cons_self
  have work7 := work.changes keep7 (List.forall_mem_singleton.mpr
    ⟨_, List.mem_cons_of_mem _ own, head⟩)
  have trail7 := trail.changes keep7 (List.forall_mem_singleton.mpr own7)
    (List.forall_mem_singleton.mpr ⟨(obj, 16), by simp, head⟩)
  have error7 := error.keeps (.changes keep7 (List.forall_mem_singleton.mpr own7))
    (work7.live _ List.mem_cons_self) (work.owned (r := (obj + 8#64, 8))
      ⟨_, List.mem_cons_of_mem _ own, tail⟩) (List.forall_mem_singleton.mpr split)
    (List.forall_mem_singleton.mpr (textO.symm.mono head))
  have clear7 (o : Word) (n : Nat) (fit : (o + 16384#64).toNat + n ≤ 16464) :
      Clear [(obj, 8)] (q + o) n := Clear.apart (r := (q + o, n))
    (List.forall_mem_singleton.mpr ((awayO.mono head).mono_right (frame.slot o n fit)))
  have saved7 := saves.changes keep7 (clear7 48#64 32 (by decide)) (by simp [throwSaved])
  have first7 := (keep7.read (clear7 8#64 8 (by decide))).trans first
  have cap7 := (keep7.read (clear7 24#64 8 (by decide))).trans cap
  simp only [List.forall_mem_cons] at same7
  obtain ⟨a2, a8, a18, a⟩ := same7
  -- the string is released
  refine .code path (disposeText h.linked ses frame ⟨pc7, rfl, link7, a2.trans top, fun _ _ => rfl⟩
    (by decide) arg7 first7 cap7 (work7.perm (.swap _ _ _)) trail7 (by simp)
    fun v site8 keep8 work8 trail8 => ?_)
  have below : ∀ r ∈ spots q belowSlots, Apart r (obj, 16) ∧ Apart r (rep, 47) := fun r mem =>
    ⟨(awayO.mono_right (frame.slots (by decide) r mem)).symm,
      (textS.mono_right (frame.slots (by decide) r mem)).symm⟩
  have gap8 : ∀ r ∈ (buf, 23) :: spots q belowSlots, Apart r (obj, 16) ∧ Apart r (rep, 47) :=
    List.forall_mem_cons.mpr ⟨⟨bufO, textB.symm⟩, below⟩
  have clear8 {r : Word × Nat} (gap : ∀ z ∈ (buf, 23) :: spots q belowSlots, Apart z r) :
      Clear ((buf, 23) :: spots q belowSlots) r.1 r.2 := Clear.apart gap
  have error8 := error7.keeps keep8 (work8.live _ List.mem_cons_self) (work7.owned
    (r := (obj + 8#64, 8)) ⟨_, List.mem_cons_of_mem _ own, tail⟩)
    (fun r mem => (gap8 r mem).1.mono_right tail) (fun r mem => (gap8 r mem).2)
  have table8 := (keep8.read (work7.owned (r := (obj, 8)) ⟨_, List.mem_cons_of_mem _ own, head⟩)
    (clear8 fun r mem => (gap8 r mem).1.mono_right head)).trans table7
  have bufS := work.away (buf, 23) (by simp)
  have saved8 := saved7.keeps keep8 (work7.owned (r := (q + 48#64, 32))
      ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩)
    (clear8 (r := (q + 48#64, 32)) (List.forall_mem_cons.mpr
      ⟨bufS.mono_right (frame.slot _ _ (by decide)), spots_apart (zs := [(48#64, 32)])
        (by decide) |> fun gap r mem => gap r mem _ (by simp [spots])⟩)) (by simp [throwSaved])
  obtain ⟨pc8, r8', m8⟩ := v
  obtain ⟨pcE, top8, kept8⟩ := site8
  dsimp only at *
  subst pcE
  -- the call of the runtime
  obtain ⟨x, path, pc9, link9, rfl, x10, x11, x12, same9⟩ := numberRaise
    (helpers.work ses work8) ((kept8 18 (by decide)).trans (a18.trans r18))
  simp only [List.forall_mem_cons] at same9
  obtain ⟨b2, b8, b18, b⟩ := same9
  have inSaved : ∀ j ∈ numberHeld, j ∈ saved := by decide
  obtain ⟨there, caught, rsp, regs⟩ := caught_number mem (b2.trans top8) link9 saved8
    fun j mem => (b j mem).trans ((kept8 j (inSaved j mem)).trans ((a j mem).trans (held j mem)))
  refine .code path (raise (n := 22) h.cover ses frame (by decide) (by decide)
    ⟨pc9, rfl, link9, b2.trans top8, fun _ _ => rfl⟩ (by decide) work8 trail8
    ⟨_, List.mem_singleton_self _, ?_⟩ (by simp)
    ⟨error8, work8.live (obj, 16) (by simp), level, textO.symm, table8, by decide⟩ x10 x11 x12
    (h.loaded work8) caught ?_ fun v raised work10 trail10 => ?_)
  · rw [throwRange, BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  · rw [rsp, b2.trans top8]
    have size : (q + 80#64 - q).toNat = 80 := by bv_omega
    rw [size]
    simpa using (frame.room ses).span 0#64 80 (by decide)
  · exact next v ⟨raised.pc, (raised.kept 2 (by simp)).trans rsp, fun j mem =>
      (raised.kept j (List.mem_cons_of_mem _ mem)).trans (regs j mem)⟩ raised.raised trail10.keeps
      work10

end BtcLean.Impl.ISA.RV64.CoreEval
