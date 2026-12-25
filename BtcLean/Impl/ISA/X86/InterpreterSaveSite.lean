import BtcLean.Impl.ISA.X86.InterpreterCopy
import BtcLean.Impl.ISA.X86.InterpreterRetop

/-!
  # A copy from the stack to the frame on x86-64

  The handlers first build a copy of each element in a vector in the frame.
  The definitions split the code of one such copy into parts. The parts
  differ between the handlers only in registers and addresses.

  Checked claims:
  * `SaveSite.of`: the parts together add the copy to the vectors in the
    frame, with one request for storage.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The code finds the element that is `j` places below the end of the stack,
clears the slot of its copy and asks for a block. The stack has `need`
elements or more. `good` names the registers that hold the address of the
header and the size. -/
def SaveStart (slot : Word) (j need start hold got : Nat) (pre : Word → (Nat → Word) → Prop)
    (good : Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec out head a : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄
    ⦃n count cap : Nat⦄, Body p m sp vec out (count + j) cap → need ≤ count + j → r 4 = sp →
    r 5 = sp + 1840#64 → pre vec r → head = out + word (24 * count) → readLE m head 8 = a →
    readLE m (head + 8#64) 8 = a + word n → n ≤ 520 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 start, r, f, m, fs⟩ (fun u => ∃ g heap,
      g 5 = r 5 ∧ g 12 = r 12 ∧ Changes (spots sp [(56#64, 8), (slot, 24)]) m heap ∧
      good head n g ∧ Requested fs sp g hold got n heap u)

/-- The copy itself. -/
def SaveHold (slot : Word) (j hold back done : Nat) (good : Word → Nat → (Nat → Word) → Prop)
    (g' : (Nat → Word) → Nat → Word → Nat → Word) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec out head a w : Word⦄ ⦃g : Nat → Word⦄
    ⦃n count cap : Nat⦄, Body p m sp vec out (count + j) cap → head = out + word (24 * count) →
    n ≤ 520 → g 5 = sp + 1840#64 → good head n g →
    HoldCode p fs sp head a (sp + slot) w n g hold back done (g' g n) id

/-- The code after the copy writes the end of the contents. The registers then
have the values that the next part needs. -/
def SaveFinish (slot : Word) (done next : Nat) (g' : (Nat → Word) → Nat → Word → Nat → Word)
    (after : Word → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec b : Word⦄ ⦃g r : Nat → Word⦄ ⦃f : Flags⦄ ⦃n : Nat⦄,
    Linked p m → StackRoom p 65760 1856 0 sp → readLE m (sp + 160#64) 8 = vec → r 4 = sp →
    r 5 = sp + 1840#64 → (∀ j ∈ calleeSaved, r j = g' g n b j) → r 1 = b →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 done, r, f, m, fs⟩ (fun u =>
      Reached fs sp r next (storeLE 8 m (sp + slot + 8#64) (b + word n)) u ∧ after vec u.regs)

/-- The code from `start` to `next` copies the element that is `j` places below
the end of the stack to the slot. -/
def SaveSite (slot : Word) (j need start next : Nat) (pre after : Word → (Nat → Word) → Prop) :
    Prop :=
  ∀ ⦃p : Permissions⦄ ⦃H : Heap (Data p)⦄ ⦃lib : Library⦄ ⦃S : Word × Nat⦄ ⦃base init : Memory⦄
    ⦃fs : Word⦄ ⦃E : EvalCall⦄ ⦃mine : List (Word × Nat)⦄ ⦃k n : Nat⦄ ⦃old : Word⦄ ⦃room : Nat⦄
    ⦃last : List UInt8⦄ ⦃out : Word⦄ ⦃cap : Nat⦄ ⦃front tail : List StackRow⦄ ⦃row : StackRow⦄
    ⦃vs : List Spare⦄ ⦃u : State⦄ ⦃post : State → Prop⦄,
    EvalFixed p H lib S base init fs E →
    Loaded H S base init E mine (k + 1) u.mem n old room last out cap (front ++ row :: tail) vs
      [] → tail.length + 1 = j → need ≤ front.length + j → (slot, 24) ∉ vs.map Spare.header →
    EvalSite fs E (evalEntry + BitVec.ofNat 64 start) u → pre E.vec u.regs →
    (∀ v t, Loaded H S base init E mine k v.mem n old room last out cap (front ++ row :: tail)
      (⟨slot, t, row.bytes⟩ :: vs) [] → EvalSite fs E (evalEntry + BitVec.ofNat 64 next) v →
      after E.vec v.regs → Served p lib post v) → Served p lib post u

variable {slot : Word} {j need start hold got back done next : Nat}
  {pre after : Word → (Nat → Word) → Prop} {good : Word → Nat → (Nat → Word) → Prop}
  {g' : (Nat → Word) → Nat → Word → Nat → Word}

/-- The parts together copy the element. -/
theorem SaveSite.of (startC : SaveStart slot j need start hold got pre good)
    (gotC : ∀ p, GotCode p got hold) (holdC : SaveHold slot j hold back done good g')
    (backC : ∀ p g n, BackCode p (g' g n) back done id)
    (finish : SaveFinish slot done next g' after) (frame : ∀ g n b, g' g n b 5 = g 5)
    (script : ∀ g n b, g' g n b 12 = g 12) (mem : (slot, 24) ∈ spareSlots)
    (user : (evalEntry + BitVec.ofNat 64 got).toNat < 2 ^ 47 ∧
      (evalEntry + BitVec.ofNat 64 back).toNat < 2 ^ 47) :
    SaveSite slot j need start next pre after := by
  intro p H lib S base init fs E mine k n old room last out cap front tail row vs u post fixed h
    size enough free site at_ goal
  have short : row.bytes.length ≤ 520 := h.stage.short row (by simp)
  have lt : front.length < (front ++ row :: tail).length := by simp
  have header := h.stage.headers lt
  rw [List.getElem_append_right le_rfl] at header
  simp only [Nat.sub_self, List.getElem_cons_zero] at header
  have body := h.stage.body fixed
  rw [List.length_append, List.length_cons, size] at body
  have source : Source E out (front ++ row :: tail) vs (out + word (24 * front.length)) row.ptr
      row.bytes := .inl ⟨front.length, lt, rfl, by simp, by simp⟩
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frameU, scriptU, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, g, heap, g5, g12, keep, ok, req⟩ := startC (f := f) (fs := fsU) body enough
    top frameU at_ rfl header.1 header.2.1 short
  refine .code path ?_
  have dfV := path.direction.trans df
  have cleared := h.changes fixed keep rfl (List.forall_mem_cons.mpr
    ⟨fun z own => ?_, List.forall_mem_singleton.mpr fun z own => ?_⟩)
    (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr (spare_state _ mem)⟩)
    (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr (spare_slot mem)⟩)
  rotate_left
  · obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact call_spare (56#64, 8) (by simp [callSlots]) _ (h.slots v own')
  · obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact spare_apart _ mem _ (h.slots v own') fun eq =>
      free (eq ▸ List.mem_map_of_mem own')
  have now : Loaded H S base init E mine (k + 1) v.mem n old room last out cap
      (front ++ row :: tail) vs [] := by
    by_cases none : row.bytes.length = 0
    · rw [Requested, ite_eq_left none] at req
      rw [req.1.mem]
      exact cleared
    · rw [Requested, ite_eq_right none] at req
      exact cleared.calls fixed ((link_changes req.1).parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩))
  refine now.copy (D := E.sp + slot) fixed source (.inl ⟨slot, mem, free, rfl⟩) short rfl (gotC p)
    (holdC body rfl short (g5.trans frameU) ok) (fun _ => backC p g _) user req dfV
    fun x t filled site r1 dfX => ?_
  have linked := fixed.linked.work fixed.ses filled.loaded.stage.work
  have vecAt := filled.loaded.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have x5 := (site.kept 5 (by decide)).trans ((frame g _ t).trans (g5.trans frameU))
  have x12 := (site.kept 12 (by decide)).trans ((script g _ t).trans (g12.trans scriptU))
  obtain ⟨pcX, rX, fX, mX, fsX⟩ := x
  obtain ⟨pcE, tlsX, topX, keptX, -⟩ := site
  dsimp only at *
  subst pcE tlsX
  obtain ⟨-, z, pathZ, siteZ, r0⟩ := finish (f := fX) (fs := fsX) (g := g) linked
    (fixed.frame.room fixed.ses (by decide)) vecAt topX x5 keptX r1
  refine .code pathZ (goal z t ?_ ⟨siteZ.pc, siteZ.top, (siteZ.kept 5 (by decide)).trans x5,
    (siteZ.kept 12 (by decide)).trans x12, siteZ.tls, pathZ.direction.trans dfX⟩ r0)
  rw [siteZ.mem]
  obtain ⟨state, fit, apart⟩ := spare_end_state _ mem
  refine filled.slot (os := [(slot + 8#64, 8)]) fixed mem ?_ rfl free
    (List.forall_mem_singleton.mpr fun z own => ?_) (List.forall_mem_singleton.mpr apart)
    (List.forall_mem_singleton.mpr state) (List.forall_mem_singleton.mpr fit)
    (StackReads.eight _ _ _)
  · rw [BitVec.add_assoc]
    exact StackReads.spot .refl _ ⟨_, List.mem_cons_self, by
      rw [BitVec.sub_self]
      exact Nat.le_refl 8⟩
  · obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact spare_end _ mem _ (h.slots v own') fun eq => free (eq ▸ List.mem_map_of_mem own')

end BtcLean.Impl.ISA.X86.Interpreter
