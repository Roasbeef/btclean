import BtcLean.Impl.ISA.RV64.CoreThrowRaise
import BtcLean.Impl.ISA.RV64.CoreThrowText

/-!
  # A number that is too long throws on RV64

  Checked claims:
  * `numberThrows`: if an element has more bytes than the limit, the
    constructor of `CScriptNum` does not return to its caller. Control goes
    to the catch block of EvalScript with the registers of the call. All
    blocks of the exception are released or belong to the runtime.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell q vec ptr : Word} {mine : List (Word × Nat)} {k limit o : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8}

/-- The constructor throws. -/
theorem numberThrows (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (ses : Session p H lib S base cell) (frame : StackFrame S 16384 80 q) (mem : o ∈ numberCalls)
    (call : Calling (q + 80#64) g m coreRV64ReadNumberBase (coreRV64EvalScriptBase + word o) u)
    (element : Operand p H S u.mem vec ptr bytes) (from_ : u.regs 11 = vec)
    (largest : u.regs 13 = word limit) (long : limit < bytes.length)
    (work : HeapWork H S base u.mem mine (k + 3))
    (next : ∀ v, CallSite (q + 80#64) g (coreRV64EvalScriptBase + 16880) v →
      F.raised v.mem (v.regs 10) → H.Keeps (spots q throwSlots) u.mem v.mem →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post u := by
  have room : ThrowRoom p q := frame.room ses
  have small := element.small
  have scratch (s : ThrowService) (short : s.depth = 4096) :
      ∃ r ∈ spots q throwSlots, Part (throwRange s q) r :=
    ⟨_, List.mem_singleton_self _, by rw [throwRange_number s short]; exact .offsets (by decide)⟩
  have spot (s : ThrowService) (short : s.depth = 4096) :
      [throwRange s q] = spots q [(18446744073709547520#64, 4096)] := by
    rw [throwRange_number s short]
    rfl
  have inSaved : ∀ j ∈ numberHeld, j ∈ saved := by decide
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, -, link, top, kept⟩ := call
  dsimp only at *
  -- the size test
  obtain ⟨t, path, pc1, link1, top1, arg1, keep1, saved1, same1⟩ := numberLong
    (helpers.work ses work) room (frame.seen ses work) top link from_ largest element.read
    element.even (element.away.mono frame.inside).reads element.first element.last long (by omega)
  obtain ⟨work1, trail1⟩ := frame.stored (zs := throwSlots) (start := m0) work .start keep1
    (by decide) (by decide)
  refine .code path (newException h.cover ses frame (by decide) (by decide)
    ⟨pc1, rfl, link1, top1, fun _ _ => rfl⟩ (by decide) arg1 work1 trail1 (scratch .allocate rfl)
    fun v site2 keep2 level work2 trail2 => ?_)
  rw [spot .allocate rfl] at keep2
  have saved2 := frame.saved work1 saved1 keep2 (lo := 48#64) (n := 32) (by decide) (by decide)
    (by simp [throwSaved])
  obtain ⟨pc2, r2, m2⟩ := v
  obtain ⟨pcE, top2, kept2⟩ := site2
  dsimp only at *
  subst pcE
  -- the text
  obtain ⟨t, path, pc3, link3, rfl, x10, x11, x8, x18, same3⟩ := numberMessage
    (helpers.work ses work2) top2 rfl
  simp only [List.forall_mem_cons (p := fun j => t.regs j = r2 j)] at same3
  refine .code path (textString h ses frame ⟨pc3, rfl, link3, same3.1.trans top2, fun _ _ => rfl⟩
    (by decide) x10 x11 work2 fun v buf site4 first4 count4 cap4 work4 trail4 => ?_)
  have saved4 := frame.saved work2 saved2 trail4.keeps (lo := 48#64) (n := 32) (by decide)
    (by decide) (by simp [throwSaved])
  replace trail4 := trail2.trans trail4 (List.forall_mem_singleton.mpr
    ⟨_, List.mem_append_left _ (List.mem_singleton_self _), .offsets (by decide)⟩)
  obtain ⟨pc4, r4, m4⟩ := v
  obtain ⟨pcE, top4, kept4⟩ := site4
  dsimp only at *
  subst pcE
  -- the object's copy
  obtain ⟨t, path, pc5, link5, rfl, y10, y11, same5⟩ := numberDescribe (helpers.work ses work4)
    ((kept4 8 (by decide)).trans x8) ((kept4 18 (by decide)).trans x18)
  simp only [List.forall_mem_cons (p := fun j => t.regs j = r4 j)] at same5
  have pair := List.pairwise_cons.mp work4.apart
  refine .code path (describe (n := 22) h.cover ses frame (by decide) (by decide)
    ⟨pc5, rfl, link5, same5.1.trans top4, fun _ _ => rfl⟩ (by decide) work4 trail4
    (scratch .describe rfl) y10 y11 level ?_ (by simp) (by simp) (by simp)
    (pair.1 _ List.mem_cons_self).symm first4 ?_ (by decide) (frame.slot _ _ (by decide)) ?_
    fun v rep site6 keep6 error6 work6 trail6 => ?_)
  · have := (room.even 8#64 8 (by decide))
    exact this
  · rw [BitVec.add_assoc]
    exact count4
  · rw [throwRange_number .describe rfl]
    exact SlotsApart.spots (sp := q) (r := (18446744073709547520#64, 4096)) (s := (8#64, 16))
      (by decide)
  rw [throwRange_number .describe rfl] at keep6
  have obj : (r2 10, 16) ∈ (rep, 47) :: (buf, 23) :: (r2 10, 16) :: mine := by simp
  have awayO := work6.away _ obj
  have clear6 (o : Word) (n : Nat) (fit : (o + 16384#64).toNat + n ≤ 16464)
      (gap : SlotsApart (18446744073709547520#64, 4096) (o, n)) :
      Clear [(r2 10, 16), (q + 18446744073709547520#64, 4096)] (q + o) n :=
    Clear.apart (r := (q + o, n)) (List.forall_mem_cons.mpr
      ⟨awayO.mono_right (frame.slot o n fit), List.forall_mem_singleton.mpr gap.spots⟩)
  have own5 (o : Word) (n : Nat) (fit : (o + 16384#64).toNat + n ≤ 16464) :
      H.Owned t.mem (q + o) n :=
    work4.owned (r := (q + o, n)) ⟨S, List.mem_cons_self, frame.slot o n fit⟩
  have saved6 := saved4.keeps keep6 (own5 48#64 32 (by decide))
    (clear6 48#64 32 (by decide) (by decide)) (by simp [throwSaved])
  have first6 := (keep6.read (own5 8#64 8 (by decide)) (clear6 8#64 8 (by decide)
    (by decide))).trans first4
  have cap6 := (keep6.read (own5 24#64 8 (by decide)) (clear6 24#64 8 (by decide)
    (by decide))).trans cap4
  -- the class and the throw
  exact numberRaised (g := r) h helpers ses frame mem site6.pc site6.top
    ((site6.kept 8 (by decide)).trans (same5.2.1.trans ((kept4 8 (by decide)).trans x8)))
    ((site6.kept 18 (by decide)).trans (same5.2.2.1.trans ((kept4 18 (by decide)).trans x18)))
    (fun j mem => (site6.kept j (inSaved j mem)).trans ((same5.2.2.2 j mem).trans
      ((kept4 j (inSaved j mem)).trans ((same3.2 j mem).trans ((kept2 j (inSaved j mem)).trans
        (same1 j mem)))))) saved6 first6 cap6 error6 level work6 trail6
    fun v site raised keep work => next v
      ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (kept j mem)⟩ raised keep work

end BtcLean.Impl.ISA.RV64.CoreEval
