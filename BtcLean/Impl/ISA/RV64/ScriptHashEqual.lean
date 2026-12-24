import BtcLean.Impl.ISA.RV64.ExecuteEqualInvoke
import BtcLean.Impl.ISA.RV64.ExecuteEqualObject
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.ScriptHashEqualPush
import BtcLean.Impl.ISA.RV64.ScriptHashPops

/-!
  # OP_EQUAL in the locking script of a P2SH output on RV64

  The handler pops the commitment and the digest, compares the 20 bytes and
  pushes the Boolean. The allocation of a true Boolean is a contract of the
  library.

  Checked claims:
  * Every run returns nil to the dispatcher.
  * The top item is then true exactly when the two byte strings are equal.
  * Everything else that the callers use is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main left right lcap rcap g : Word}
  {d e : Nat}

/-- Every run of the handler returns nil with the Boolean on the stack. -/
theorem equalRun (makes : GoType.Makes p lib H e)
    (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 136 ≤ a.depth ∧ e ≤ a.depth) (slots : 168 ≤ a.top)
    (code : Linked p I m (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (jump : Linked p I m (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline))
    (compare : Linked p I m (btcdRV64MemEqualBase, btcdRV64MemEqual))
    (object : Linked p I m (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (body : Linked p I m (btcdRV64NewObjectBase, btcdRV64NewObject))
    (type : Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size ∧
      Span I btcdRV64TrueTypeBase btcdRV64TrueType.size ∧
      Mapped btcdRV64TrueTypeBase btcdRV64TrueType m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (link : r 1 = btcdRV64DispatchOpcodeBase + 1658) (top : r 2 = a.sp + 120) (thread : r 27 = g)
    (receiver : r 14 = vm) (bound : d + 2 ≤ 1000)
    (header : SliceAt m (vm + 288) main (word (d + 2)) 1003)
    (second : SliceAt m (StackPush.slot main (d + 1)) right 20 rcap)
    (first : SliceAt m (StackPush.slot main d) left 20 lcap)
    (lefts : Span I left 20 ∧ Span p.readable left 20)
    (rights : Span I right 20 ∧ Span p.readable right 20) (distinct : right ≠ left)
    (room : H.charge 1 ≤ H.room m)
    (next : ∀ t ptr, t.pc = btcdRV64DispatchOpcodeBase + 1658 → t.regs 2 = a.sp + 120 →
      t.regs 27 = g → t.regs 10 = 0 ∧ t.regs 11 = 0 →
      Equaled p H a g I vm main ptr
        (decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j))) d m t.mem →
      Served p lib post t) :
    Served p lib post ⟨btcdRV64OpcodeEqualBase, r, m⟩ := by
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  refine popsRun f own align items mainAligned apart deep.1 slots code nip link top thread
    receiver bound header second first ?_
  intro r4 m4 sp4 g4 a4 b4 d4 popped size saved
  have image {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 m4 :=
    popped.frame.mapped l.2.1 l.2.2
  -- The comparison.
  refine Served.block (callMemEqual (sp := a.sp) (a := right) (image code) code.1
    (image jump) jump.1 sp4 d4 b4 (f.load (off := 80) (by omega) (by decide))
    (f.load (off := 104) (by omega) (by decide)) size saved) ?_
  rintro ⟨pc, r5, m5⟩ ⟨at5, link5, sp5, g5, a5, b5, c5, mem5⟩
  dsimp only at at5 link5 sp5 g5 a5 b5 c5 mem5
  subst pc m5
  refine Served.block (OpCheckSig.returns_arrive (memEqual (a := right) (b := left)
    (image compare) compare.1 rights.2 lefts.2 distinct a5 (b5.trans a4) c5
    (by rw [link5]; decide))) ?_
  rintro ⟨pc, r6, m6⟩ ⟨at6, sp6, g6, mem6, bits, same⟩
  dsimp only at at6 sp6 g6 mem6 bits same
  rw [link5] at at6
  subst pc m6
  have input (x : Word) (mem : I x) : m4 x = m x := popped.frame.same x mem
  have result : r6 10 = 1 ↔ ∀ j : Nat, j < 20 → m (right + word j) = m (left + word j) := by
    refine same.trans (forall_congr' fun j => forall_congr' fun hj => ?_)
    rw [input _ (rights.1.2 j hj), input _ (lefts.1.2 j hj)]
  have sp6' : r6 2 = a.sp := sp6.trans sp5
  have g6' : r6 27 = g := g6.trans (g5.trans g4)
  rcases bits with no | yes
  · refine Served.block (unequalNil (image code) code.1 no) ?_
    rintro ⟨pc, r7, m7⟩ ⟨at7, sp7, g7, a7, b7, mem7⟩
    dsimp only at at7 sp7 g7 a7 b7 mem7
    subst pc m7
    have differ : decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) = false :=
      decide_eq_false fun all => by
        have one := result.mpr all
        rw [no] at one
        exact absurd one (by decide)
    rw [differ] at next
    exact equalPush (bit := false) f own align items mainAligned apart slots (by omega) code
      barrier popped (Nat.zero_le _) nofun (sp7.trans sp6') (g7.trans g6') b7
      fun t => next t (r7 10)
  -- A true result needs a byte from the allocator.
  rw [decide_eq_true (result.mp yes)] at next
  refine Served.block (equalObject (image code) code.1 (image object) object.1 yes) ?_
  rintro ⟨pc, r7, m7⟩ ⟨at7, link7, sp7, g7, a7, mem7⟩
  dsimp only at at7 link7 sp7 g7 a7 mem7
  subst pc m7
  have sp7' := sp7.trans sp6'
  have enter : GoEnter p H e 16 btcdRV64NewObjectBase btcdRV64NewObject I m
      ⟨btcdRV64NewObjectBase, r7, m4⟩ := {
    pc := rfl
    loaded := image body
    even := by dsimp only; rw [link7]; decide
    frame := by
      dsimp only
      rw [sp7', g7.trans g6']
      exact popped.frame.enter deep.2 (by omega) }
  refine (makes .one I m _ enter a7 (popped.frame.mapped type.2.1 type.2.2) type.1 (by
    have := popped.grown.room
    change H.charge 1 ≤ H.room m4
    omega)).run ?_
  rintro ⟨pc, r8, m8⟩ ⟨⟨at8, sp8, g8⟩, -, read8, write8, free8, live8, -, made⟩
  dsimp only [GoType.size] at at8 sp8 g8 read8 write8 free8 live8 made
  rw [link7] at at8
  rw [sp7'] at made sp8
  subst pc
  have codeGap : DisjointRead (r8 10) 1 btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size :=
    GoHeap.free_apart free8 ⟨code.2.1.1, fun i hi =>
      (popped.frame.safe _ (code.2.1.2 i hi)).live⟩
  have spareI (x : Word) (mem : I x) : Outside [(a.sp + 8, 8)] x := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact f.held.off_high (off := 8) (f.off x mem) (by omega)
  have frame8 := popped.frame.after made spareI
  refine Served.block (equalByte (r := r8) (frame8.mapped code.2.1 code.2.2) code.1 codeGap
    ⟨Nat.mod_one _, write8⟩) ?_
  rintro ⟨pc, r9, m9⟩ ⟨at9, sp9, g9, a9, b9, mem9⟩
  dsimp only at at9 sp9 g9 a9 b9 mem9
  subst pc
  have writes : Changes [(r8 10, 1)] m8 m9 := by
    rw [mem9]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  have whole := made.fresh free8 writes
  have spare := GoHeap.free_spare free8 writes
  have view := (H.view m8 m9 fun x mine => spare x (H.self m4 x mine)).1
  have live9 : ∀ i, i < 1 → H.live m9 (r8 10 + word i) := by rw [view]; exact live8
  have word_ (k : Nat) (hk : k + 8 ≤ 8 ∨ 16 ≤ k) (fits : k + 8 ≤ 168) :
      readLE m9 (a.sp + word k) 8 = readLE m4 (a.sp + word k) 8 :=
    whole.read (popped.frame.slot (off := k) (k := 8) (by omega)) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact f.clear (l := 8) (n := 8) (off := k) (k := 8) (by omega) (by omega) (by omega)
  have engine9 (o : Nat) (ho : o + 8 ≤ 440) :
      readLE m9 (vm + word o) 8 = readLE m4 (vm + word o) 8 :=
    whole.read (((own.after popped.grown).safe).field o 8 ho) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact (own.frame f (off := 8) (l := 8) (by omega)).field o 8 ho
  have back9 := word_ 0 (by decide) (by decide)
  rw [zero] at back9
  have pushed : Popped p H a g I vm main d (H.charge 1) m m9 := {
    frame := popped.frame.after whole spareI
    grown := by have := popped.grown.trans whole.grown; rwa [Nat.zero_add] at this
    header := by
      obtain ⟨h0, h1, h2⟩ := popped.header
      simp only [SliceAt, BitVec.add_assoc] at h0 h1 h2 ⊢
      exact ⟨(engine9 288 (by decide)).trans h0, (engine9 296 (by decide)).trans h1,
        (engine9 304 (by decide)).trans h2⟩
    back := back9.trans popped.back
    engine := (word_ 160 (by decide) (by decide)).trans popped.engine
    link := (word_ 120 (by decide) (by decide)).trans popped.link
    rest := fun x safe far miss => by
      refine (whole.kept x (safe.grown popped.grown) fun q one => ?_).trans
        (popped.rest x safe far miss)
      obtain rfl := List.mem_singleton.mp one
      have low := f.held.deep
      have eq : a.sp - word 136 + BitVec.ofNat 64 144 = a.sp + 8 := by
        rw [word]
        bv_omega
      have := (at_byte far).storeField 144 8 (by decide) 0 Nat.one_pos
      rw [eq] at this
      simpa using this }
  refine equalPush (bit := true) f own align items mainAligned apart slots (by omega) code
    barrier pushed le_rfl (fun _ => ?_) (sp9.trans sp8) (g9.trans (g8.trans (g7.trans g6'))) b9
    fun t => next t (r9 10)
  rw [a9]
  have at0 : r8 10 + word 0 = r8 10 := BitVec.add_zero _
  refine ⟨.fresh popped.frame read8 write8 free8 live9, fun old => ?_, ?_⟩
  · have := free8 0 Nat.one_pos
    rw [at0] at this
    exact this (popped.grown.live _ old)
  · rw [mem9]
    simp [storeLE]

end BtcLean.Impl.ISA.RV64.ScriptHash
