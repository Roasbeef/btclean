import BtcLean.Impl.ISA.X86.InterpreterCopy

/-!
  # A push of a vector in the frame on x86-64

  After the copies the handlers push each vector. With room in the outer
  block the copy constructor runs again. A full stack is moved to a larger
  block by a call. The definitions split the code of one push into parts.

  Checked claims:
  * `Loaded.grow`: the call pushes the vector to a full stack.
  * `PushSite.of`: the parts together push the vector, with at most two
    requests for storage.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The code compares the end of the stack with the end of its block. A full
stack leads to the call that grows it. Otherwise the code clears the next
header and asks for a block. `pre` and `good` say what is in the registers.
This is the part for one size. -/
def PushStartAt (slot : Word) (n start hold got grown : Nat)
    (pre : Word → Word → Word → Nat → (Nat → Word) → Prop)
    (goodGrow : Word → (Nat → Word) → Prop)
    (good : Word → Nat → Word → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec out t : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄
    ⦃count cap : Nat⦄, Body p m sp vec out count cap → r 4 = sp → r 5 = sp + 1840#64 →
    pre vec (out + word (24 * count)) (out + word (24 * cap)) n r → readLE m (sp + slot) 8 = t →
    readLE m (sp + slot + 8#64) 8 = t + word n → n ≤ 520 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 start, r, f, m, fs⟩ (fun u => ∃ g,
      g 5 = r 5 ∧ g 12 = r 12 ∧
      if count = cap then goodGrow vec g ∧
        Calling sp fs g m growEntry (evalEntry + BitVec.ofNat 64 grown) u ∧ u.regs 7 = vec ∧
        u.regs 6 = out + word (24 * count) ∧ u.regs 2 = sp + slot
      else ∃ heap, Changes ((out + word (24 * count), 24) :: spots sp [(56#64, 8)]) m heap ∧
        good (out + word (24 * count)) n (readLE heap (sp + 56#64) 8) g ∧
        Requested fs sp g hold got n heap u)

/-- The start of the push for all sizes. -/
def PushStart (slot : Word) (start : Nat → Nat) (hold got grown : Nat)
    (pre : Word → Word → Word → Nat → (Nat → Word) → Prop)
    (goodGrow : Word → (Nat → Word) → Prop)
    (good : Word → Nat → Word → (Nat → Word) → Prop) : Prop :=
  ∀ n, PushStartAt slot n (start n) hold got grown pre goodGrow good

/-- The copy itself. -/
def PushHold (slot : Word) (hold back : Nat) (done : Nat → Nat)
    (good : Word → Nat → Word → (Nat → Word) → Prop)
    (g' : (Nat → Word) → Word → Nat → Word → Nat → Word) (cx : Nat → Word → State → Prop) :
    Prop :=
  ∀ ⦃p : Permissions⦄ ⦃fs sp vec out t w : Word⦄ ⦃g : Nat → Word⦄ ⦃n count cap : Nat⦄,
    count < cap → n ≤ 520 → g 5 = sp + 1840#64 → good (out + word (24 * count)) n w g →
    HoldCode p fs sp vec out count cap (sp + slot) t (out + word (24 * count)) w n g hold back
      (done n) (g' g t n) (cx n)

/-- The code after the copy writes the end of the contents and the new end of
the stack. This is the part for one size. -/
def PushFinishAt (n done next : Nat) (good : Word → Nat → Word → (Nat → Word) → Prop)
    (g' : (Nat → Word) → Word → Nat → Word → Nat → Word) (cx : Nat → Word → State → Prop)
    (after : Word → Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec out b t w : Word⦄ ⦃g r : Nat → Word⦄ ⦃f : Flags⦄
    ⦃count cap : Nat⦄, Body p m sp vec out count cap → count < cap → r 4 = sp →
    r 5 = sp + 1840#64 → (∀ j ∈ calleeSaved, r j = g' g t n b j) →
    cx n b ⟨evalEntry + BitVec.ofNat 64 done, r, f, m, fs⟩ →
    (n = 0 ↔ t = 0) → good (out + word (24 * count)) n w g →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 done, r, f, m, fs⟩ (fun u => ∃ heap,
      u.regs 5 = r 5 ∧ u.regs 12 = r 12 ∧
      Changes ((out + word (24 * count), 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)]) m heap ∧
      readLE heap (out + word (24 * count)) 8 = readLE m (out + word (24 * count)) 8 ∧
      readLE heap (out + word (24 * count) + 16#64) 8 =
        readLE m (out + word (24 * count) + 16#64) 8 ∧
      readLE heap (out + word (24 * count) + 8#64) 8 = b + word n ∧
      readLE heap (vec + 8#64) 8 = out + word (24 * count) + 24#64 ∧
      after (out + word (24 * count) + 24#64) t n u.regs ∧ Reached fs sp u.regs next heap u)

/-- The end of the copy for all sizes. -/
def PushFinish (done next : Nat → Nat) (good : Word → Nat → Word → (Nat → Word) → Prop)
    (g' : (Nat → Word) → Word → Nat → Word → Nat → Word) (cx : Nat → Word → State → Prop)
    (after : Word → Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ n, PushFinishAt n (done n) (next n) good g' cx after

/-- The code after the call that grows the stack. -/
def PushGrown (slot : Word) (grown : Nat) (next : Nat → Nat)
    (goodGrow : Word → (Nat → Word) → Prop) (after : Word → Word → Nat → (Nat → Word) → Prop) :
    Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp vec out t : Word⦄ ⦃g r : Nat → Word⦄ ⦃f : Flags⦄
    ⦃n count cap : Nat⦄, Body p m sp vec out count cap → r 4 = sp → r 5 = sp + 1840#64 →
    (∀ j ∈ calleeSaved, r j = g j) → goodGrow vec g → readLE m (sp + slot) 8 = t →
    (n = 0 ↔ t = 0) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 grown, r, f, m, fs⟩ (fun u =>
      u.regs 5 = r 5 ∧ u.regs 12 = r 12 ∧ after (out + word (24 * count)) t n u.regs ∧
      Reached fs sp u.regs (next n) m u)

/-- The code from `start` to `next` pushes the vector in the slot. -/
def PushSite (slot : Word) (start next : Nat → Nat)
    (pre : Word → Word → Word → Nat → (Nat → Word) → Prop)
    (after : Word → Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃H : Heap (Data p)⦄ ⦃lib : Library⦄ ⦃S : Word × Nat⦄ ⦃base init : Memory⦄
    ⦃fs : Word⦄ ⦃E : EvalCall⦄ ⦃mine : List (Word × Nat)⦄ ⦃k n : Nat⦄ ⦃old : Word⦄ ⦃room : Nat⦄
    ⦃last : List UInt8⦄ ⦃out : Word⦄ ⦃cap : Nat⦄ ⦃rows : List StackRow⦄ ⦃vs : List Spare⦄
    ⦃t : Word⦄ ⦃bytes : List UInt8⦄ ⦃u : State⦄ ⦃post : State → Prop⦄,
    EvalFixed p H lib S base init fs E →
    Loaded H S base init E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap rows
      vs [] →
    ⟨slot, t, bytes⟩ ∈ vs → bytes.length ≤ 520 → rows.length ≤ 4000256 →
    EvalSite fs E (evalEntry + BitVec.ofNat 64 (start bytes.length)) u →
    pre E.vec (nextPlace out rows) (out + word (24 * cap)) bytes.length u.regs →
    (∀ v out' cap' a, Loaded H S base init E mine k v.mem n old room last out' cap'
      (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 (next bytes.length)) v →
      after (nextPlace out' (rows ++ [⟨a, bytes.length, bytes⟩])) t bytes.length v.regs →
      Served p lib post v) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base init m : Memory} {fs old out t slot back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The room for one push of an opcode that saw a stack of `i` elements. -/
theorem Loaded.ready {i : Nat} (h : Loaded H S base init E mine (k + (2 + share i)) m n old room
    last out cap rows vs []) (le : rows.length ≤ i + 2) : Loaded H S base init E mine
      (k + 1 + growth rows.length cap) m n old room last out cap rows vs [] :=
  h.less (by have := growth_share cap le; omega)

/-- The call of the insertion with a full stack and a vector in the frame. -/
theorem Loaded.grow (fixed : EvalFixed p H lib S base init fs E)
    (h : Loaded H S base init E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room last
      out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (call : Calling E.sp fs g m growEntry back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec)
    (pos : u.regs 6 = nextPlace out rows) (src : u.regs 2 = E.sp + slot)
    (full : rows.length = cap) (few : rows.length ≤ 4000256)
    (next : ∀ v out' cap' a, CallSite E.sp fs g back v →
      Loaded H S base init E mine k v.mem n old room last out' cap'
        (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  have item (v : Spare) (own : v ∈ vs) : Item p H S E u.mem out cap (E.sp + v.slot) v.ptr
      v.bytes.length v.bytes :=
    h.stage.slotItem fixed (h.vecs v own) (Spare.fit (h.slots v own))
      (fun z mem' => spare_grow _ (h.slots v own) z mem')
      fun b own' => List.mem_append_right _ (Loaded.own own b own')
  refine h.stage.grow fixed (item _ mem) call df user dst pos src full few short
    fun v out' a site keep stage => next v out' _ a site (h.keeps fixed stage keep ?_ ?_)
  · exact fun r own v own' => (item v own').headerClear r own
  · intro r own b own'
    obtain ⟨v, mem', inside⟩ := List.mem_flatMap.mp own'
    by_cases none : v.bytes.length = 0
    · rw [Spare.blocks, none, scriptBlocks_none] at inside
      exact absurd inside List.not_mem_nil
    · rw [Spare.blocks, blocks_some none] at inside
      obtain rfl := List.mem_singleton.mp inside
      exact (item v mem').contentsClear r own

variable {hold got grown backN : Nat} {start done next : Nat → Nat}
  {pre : Word → Word → Word → Nat → (Nat → Word) → Prop} {goodGrow : Word → (Nat → Word) → Prop}
  {good : Word → Nat → Word → (Nat → Word) → Prop}
  {g' : (Nat → Word) → Word → Nat → Word → Nat → Word} {cx : Nat → Word → State → Prop}
  {after : Word → Word → Nat → (Nat → Word) → Prop}

/-- The parts together push the vector. -/
theorem PushSite.of (startC : PushStart slot start hold got grown pre goodGrow good)
    (gotC : ∀ p, GotCode p got hold) (holdC : PushHold slot hold backN done good g' cx)
    (backC : ∀ p fs sp vec out count cap g t n, 1 < n → BackCode p fs sp vec out count cap
      (g' g t n) backN (done n) (cx n))
    (finish : PushFinish done next good g' cx after)
    (grownC : PushGrown slot grown next goodGrow after)
    (frame : ∀ g t n b, g' g t n b 5 = g 5) (script : ∀ g t n b, g' g t n b 12 = g 12)
    (user : (evalEntry + BitVec.ofNat 64 got).toNat < 2 ^ 47 ∧
      (evalEntry + BitVec.ofNat 64 backN).toNat < 2 ^ 47 ∧
      (evalEntry + BitVec.ofNat 64 grown).toNat < 2 ^ 47) :
    PushSite slot start next pre after := by
  intro p H lib S base init fs E mine k n old room last out cap rows vs t bytes u post fixed h mem
    short few site at_ goal
  have body := h.stage.body fixed
  have source : Source E out rows vs (E.sp + slot) t bytes := .inr ⟨_, mem, rfl, rfl, rfl⟩
  obtain ⟨first, stop, -, -⟩ := h.source fixed source short
  have null := (h.vecs _ mem).null
  dsimp only at null
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frameU, scriptU, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, g, g5, g12, req⟩ := startC _ (f := f) (fs := fsU) body top frameU at_
    first stop short
  refine .code path ?_
  have dfV := path.direction.trans df
  by_cases full : rows.length = cap
  · rw [ite_eq_left full] at req
    obtain ⟨ok, call, dst, pos, src⟩ := req
    have now := h.calls fixed ((link_changes call).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩))
    rw [growth_full full.ge] at now
    refine now.grow fixed mem short call dfV user.2.2 dst pos src full few
      fun z out' cap' a siteZ grew => ?_
    have bodyZ := grew.stage.body fixed
    obtain ⟨firstZ, -, -, -⟩ := grew.source fixed (.inr ⟨_, mem, rfl, rfl, rfl⟩) short
    obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
    obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
    dsimp only at *
    subst pcE tlsZ
    obtain ⟨-, x, pathX, x5, x12, last, siteX⟩ := grownC (f := fZ) (fs := fsZ) bodyZ topZ
      ((keptZ 5 (by decide)).trans (g5.trans frameU)) keptZ ok firstZ null
    refine .code pathX (goal x out' cap' a (siteX.mem.symm ▸ grew) ⟨siteX.pc, siteX.top,
      x5.trans ((keptZ 5 (by decide)).trans (g5.trans frameU)),
      x12.trans ((keptZ 12 (by decide)).trans (g12.trans scriptU)),
      siteX.tls, pathX.direction.trans dfZ⟩ last)
  · rw [ite_eq_right full] at req
    obtain ⟨heap, keep, ok, req⟩ := req
    have some : rows.length < cap := lt_of_le_of_ne h.stage.stack.fits full
    have target : Target E out cap rows vs (nextPlace out rows) := .inr ⟨some, rfl⟩
    have spill_ : (E.sp + 56#64, 8) ∈ spots E.sp callSlots := List.mem_map_of_mem
      (f := fun o : Word × Nat => (E.sp + o.1, o.2)) (a := (56#64, 8)) (by simp [callSlots])
    have now := h.target fixed target (keep.parts (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
        ⟨(E.sp + 56#64, 8), List.mem_cons_of_mem _ spill_, .refl⟩⟩))
    have same : v.mem = heap ∨ Changes (spots E.sp [(18446744073709551608#64, 8)]) heap v.mem := by
      by_cases none : bytes.length = 0
      · rw [Requested, ite_eq_left none] at req
        exact .inl req.1.mem
      · rw [Requested, ite_eq_right none] at req
        exact .inr (link_changes req.1)
    have ready : Loaded H S base init E mine (k + 1 + growth rows.length cap) v.mem n old room last
        out cap rows vs [] := by
      rcases same with same | link
      · exact same ▸ now
      · exact now.calls fixed (link.parts
          (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩))
    have spill : readLE v.mem (E.sp + 56#64) 8 = readLE heap (E.sp + 56#64) 8 := by
      rcases same with same | link
      · rw [same]
      · exact link.read (Clear.apart (r := (E.sp + 56#64, 8)) (List.forall_mem_singleton.mpr
          (show SlotsApart (18446744073709551608#64, 8) (56#64, 8) by decide).spots))
    refine ready.fewer.copy fixed source target short spill (gotC p)
      (holdC some short (g5.trans frameU) ok) (backC p _ _ _ _ _ _ g t _) ⟨user.1, user.2.1⟩
      req dfV rfl fun x b drafted siteX r1 dfX _ => ?_
    have bodyX := drafted.loaded.stage.body fixed
    have x5 := (siteX.kept 5 (by decide)).trans ((frame g t _ b).trans (g5.trans frameU))
    have x12 := (siteX.kept 12 (by decide)).trans ((script g t _ b).trans (g12.trans scriptU))
    obtain ⟨pcX, rX, fX, mX, fsX⟩ := x
    obtain ⟨pcE, tlsX, topX, keptX, -⟩ := siteX
    dsimp only at *
    subst pcE tlsX
    obtain ⟨-, z, pathZ, heap', z5, z12, keep', a0, a16, a8, end_, last, siteZ⟩ :=
      finish _ (f := fX) (fs := fsX) bodyX some topX x5 keptX r1 null ok
    refine .code pathZ (goal z out cap b ?_ ⟨siteZ.pc, siteZ.top, z5.trans x5, z12.trans x12,
      siteZ.tls, pathZ.direction.trans dfX⟩ ?_)
    · rw [siteZ.mem]
      refine (drafted.push fixed some (keep'.parts ?_) a0 a16 a8 end_)
      exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
          ⟨(E.sp + 56#64, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ spill_), .refl⟩⟩⟩
    · have up : nextPlace out (rows ++ [⟨b, bytes.length, bytes⟩]) =
          nextPlace out rows + 24#64 := by
        rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
        exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
      rw [up]
      exact last

end BtcLean.Impl.ISA.X86.Interpreter
