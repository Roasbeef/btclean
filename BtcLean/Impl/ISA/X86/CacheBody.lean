import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CacheWorld
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.CheckedBlock
import BtcLean.Impl.ISA.X86.Slots

/-!
  # A point in the code of the signature cache on x86-64

  Behind its prologue a function keeps the caller's registers, the stack guard
  and the return link in fixed slots. It writes only to the other parts of its
  stack block and to the table.

  Checked claims:
  * The facts at one point carry over to the next one.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (CacheImports CacheTable)
open StackBlock (Within spots)

/-- The facts at the offset `off` of a function. `r` has the registers at its
entry and `g` the live registers. The function may change the ranges `q` of the
table. -/
structure Body (F : Frame) (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (q : List (Word × Nat)) (base : Memory) (r g : Nat → Word) (off : Word)
    (t : State) : Prop where
  /-- The routine is at this offset with the live registers. -/
  site : CallSite sp fs g (F.base + off) t
  /-- The memory that the code uses. -/
  world : World p F.zone sp fs T I guard t.mem
  /-- The caller's registers, the link and the guard are in their slots. -/
  kept : Slots t.mem sp (F.values r guard back)
  /-- Only the stack block and the table have changed. -/
  mem : Changes (spots sp [F.zone] ++ q) base t.mem

variable {F : Frame} {p : Permissions} {sp fs : Word} {T : CacheTable} {I : CacheImports}
  {guard back : Word} {q : List (Word × Nat)} {base : Memory} {r g g' : Nat → Word}
  {off off' : Word} {t u : State} {os : List (Word × Nat)}

/-- Each value is in one of the slots. -/
theorem Frame.values_slot {v : Word × Word} (mem : v ∈ F.values r guard back) :
    (v.1, 8) ∈ slots F.table F.own F.size := by
  simp only [Frame.values, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨s, own, rfl⟩
  · simp
  · simp
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, own, rfl⟩))

/-- The facts at a later point, after writes to the free parts of the stack
block and to the table. -/
theorem Body.next {qs : List (Word × Nat)} (h : Body F p sp fs T I guard back q base r g off t)
    (part : ∀ x ∈ q, x ∈ T.moving) (site : CallSite sp fs g' (F.base + off') u)
    (keep : Changes (spots sp os ++ qs) t.mem u.mem)
    (small : ∀ o ∈ os, ∃ f ∈ F.free, (o.1 - f.1).toNat + o.2 ≤ f.2) (sub : ∀ x ∈ qs, x ∈ q) :
    Body F p sp fs T I guard back q base r g' off' u := by
  replace keep : Changes (spots sp F.free ++ q) t.mem u.mem := by
    refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨f, own, fits⟩ := small o inside
      exact ⟨(sp + f.1, f.2), List.mem_append_left _ (List.mem_map.mpr ⟨f, own, rfl⟩),
        .offsets fits⟩
    · exact ⟨x, List.mem_append_right _ (sub x mem), .refl⟩
  have wide : Changes (spots sp F.free ++ T.moving) t.mem u.mem := keep.mono fun x mem =>
    (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
      List.mem_append_right _ (part x mem)
  refine ⟨site, h.world.after wide F.inside, fun v own => ?_, h.mem.trans ?_⟩
  · have slot := Frame.values_slot own
    refine (keep.read fun x mem => ?_).trans (h.kept v own)
    rcases List.mem_append.mp mem with mem | mem
    · exact StackBlock.clearSpot sp v.1 8 (F.clear _ slot) x mem
    · have away := (h.world.moves x (part x mem)).2
      exact (away.clear (os := [(v.1, 8)]) (by simpa [Within] using F.held _ slot) (sp + v.1, 8)
        (by simp [spots])).flip
  · refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨(sp + F.zone.1, F.zone.2), by simp [spots], .offsets (F.inside f own)⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩

/-- The same after instructions that write only to the stack block. -/
theorem Body.write (h : Body F p sp fs T I guard back q base r g off t)
    (part : ∀ x ∈ q, x ∈ T.moving) (site : CallSite sp fs g' (F.base + off') u)
    (keep : Changes (spots sp os) t.mem u.mem)
    (small : ∀ o ∈ os, ∃ f ∈ F.free, (o.1 - f.1).toNat + o.2 ≤ f.2) :
    Body F p sp fs T I guard back q base r g' off' u :=
  h.next (qs := []) part site (by simpa using keep) small (by simp)

/-- The facts after the prologue. -/
theorem Body.start (w : World p F.zone sp fs T I guard base)
    (site : CallSite sp fs g (F.base + off) t) (keep : Changes (spots sp os) base t.mem)
    (small : Within F.zone os) (kept : Slots t.mem sp (F.values r guard back)) :
    Body F p sp fs T I guard back q base r g off t := by
  refine ⟨site, w.within keep small, kept, keep.parts fun x mem => ?_⟩
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact ⟨(sp + F.zone.1, F.zone.2), by simp [spots], .offsets (small o inside)⟩

/-- The mapped code of the function at a point. -/
theorem Body.text (h : Body F p sp fs T I guard back q base r g off t) (k : CacheTableCode)
    (base_ : k.base = F.base) (code : k.code = F.code) :
    Mapped F.base F.code t.mem ∧ UserSpan p.executable F.base F.code.size :=
  base_ ▸ code ▸ h.world.linked k

/-- A branch goes on at one of two offsets with the same registers and memory. -/
theorem branch {now : Word → State → Prop} {c : Prop} [Decidable c] {here a b fs : Word}
    {s : Nat → Word} {f : Flags} {m : Memory}
    (user : (here + a).toNat < 2 ^ 47 ∧ (here + b).toNat < 2 ^ 47)
    (go : ∀ off, now off ⟨here + off, s, f, m, fs⟩) :
    CheckedArrives p ⟨if c then here + a else here + b, s, f, m, fs⟩
      (fun t => c ∧ now a t ∨ ¬c ∧ now b t) := by
  by_cases yes : c
  · rw [ite_eq_left yes]
    exact ⟨user.1, _, .refl, .inl ⟨yes, go a⟩⟩
  · rw [ite_eq_right yes]
    exact ⟨user.2, _, .refl, .inr ⟨yes, go b⟩⟩

/-- A store to the table. The proof forgets the value. -/
theorem storeAway {post : State → Prop} {pc a v here fs : Word} {s : Nat → Word} {f : Flags}
    {m : Memory} {n : Nat} {code : Array (BitVec 8)} (write : UserSpan p.writable a n)
    (text : Mapped here code m) (ex : UserSpan p.executable here code.size)
    (run : ∀ heap, Changes [(a, n)] m heap → Mapped here code heap →
      CheckedArrives p ⟨pc, s, f, heap, fs⟩ post) :
    UserSpan p.writable a n ∧ CheckedArrives p ⟨pc, s, f, storeLE n m a v, fs⟩ post := by
  have keep : Changes [(a, n)] m (storeLE n m a v) := storeLE_changes
  refine ⟨write, run _ keep (keep.mapped (fun r mem => ?_) text)⟩
  obtain rfl := List.mem_singleton.mp mem
  exact Eval.WitnessHash.codeAway write ex

/-- Take a state at a known offset of a function apart. The first names are the
facts and the state. Then come the registers, the flags, the memory, the stack
pointer, the live registers and the direction flag. -/
scoped macro "cache_open " h:ident t:ident " as " q:ident f:ident mem:ident top:ident
    kept:ident df:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $q:ident, $f:ident, $mem:ident, seg⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, tls, $df:ident⟩ := Body.site $h
     replace at_ : pc = _ := at_
     subst at_
     replace tls : _ = seg := Eq.symm tls
     subst tls
     replace $top : $q 4 = _ := $top
     replace $kept : ∀ j ∈ calleeSaved, $q j = _ := $kept))

/-- Close a goal about the callee-saved registers from the ones before the
block. The facts rewrite the changed ones. -/
scoped macro "cache_kept " kept:ident " with " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic|
    (refine calleeSaved_all.mpr ?_
     have live := calleeSaved_all.mp $kept
     simp (config := { decide := true }) only [put_apply, ↓reduceIte, live, and_self, $facts,*]))

end BtcLean.Impl.ISA.X86.CacheTables
