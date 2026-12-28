import BtcLean.Impl.ISA.RV64.TreePathLeafStore
import BtcLean.Impl.ISA.RV64.TreePathSpent
import BtcLean.Impl.ISA.RV64.TreePathStage
import BtcLean.Impl.ISA.RV64.TreePathTurn
import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # verifyWitnessProgram up to the leaf hash of a tapscript on RV64

  Checked claims:
  * `treeAdded`: if the rule of Script does not decide the spend before it runs the
    script, every run from the entry stores the BIP341 leaf hash in the new Taproot
    data. Outside of the argument slots and the pointer to these data, nothing in use
    has changed.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (TapData Wide lastRow witnessBudget)
open BtcLean.Impl.ISA.RV64.WitnessStart (kept)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (leafCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex tapLeafHash)

set_option maxRecDepth 32768

/-- The words of the frame when the function has the script. -/
def tapFrame (link vm wit : Word) (total room : Nat) (text : Word) (length size k : Nat) :
    List (Nat × Word) :=
  kept link vm wit total room ++ [(224, text), (152, word length), (168, word size)] ++
    [(200, word k)]

/-- The function has stored the leaf hash. The new Taproot data are at `o`, and the
script has its bytes at `text` and the capacity `size`. -/
structure TreeAdded (G : Ground) (f : Word) (d cost : Nat) (l : List (Nat × Word)) (wit : Word)
    (n k : Nat) (script : List UInt8) (o : Word) (t : State) : Prop where
  /-- The place. -/
  pc : t.pc = verify + word 2728
  /-- The stack pointer. -/
  stack : t.regs 2 = f
  /-- The goroutine. -/
  thread : t.regs 27 = G.g
  /-- The words of the frame. -/
  words : FrameWords t.mem f l
  /-- The changes. -/
  spent : GoSpent G.H (f + word 384) [(f + word 384 + word 8, 32), dataField G.vm] cost G.start
    t.mem
  /-- The new object can be read and written. -/
  object : Span G.p.readable o 72 ∧ Span G.p.writable o 72
  /-- It is aligned and has an address. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0
  /-- It was free at the entry. -/
  free : ∀ i < 72, ¬G.H.live G.start (o + word i)
  /-- It is in use now. -/
  used : ∀ i < 72, G.H.live t.mem (o + word i)
  /-- The engine points to it. -/
  held : readLE t.mem (dataField G.vm).1 8 = o
  /-- The fields of the object. -/
  data : TapData G.start wit n k (witnessBudget G.start wit n) o t.mem
  /-- The leaf hash. -/
  leaf : ∀ i < 32, t.mem (o + word 28 + word i) = ((tapLeafHash 0xc0 script).getD i 0).toBitVec

variable {G : Ground} {lib : Library} {I : Word → Prop} {f wit link : Word}
  {d room below e fee most more : Nat} {witness inputs : List (List UInt8)}
  {key control script : List UInt8} {s : State} {post : State → Prop}

/-- The Taproot data depend only on the bytes of the object. -/
theorem _root_.BtcLean.Impl.ISA.RV64.WitnessKeyPath.TapData.moved {m t u : Memory} {n k : Nat}
    {size o : Word} (h : TapData m wit n k size o t)
    (same : ∀ i, i < 28 ∨ 60 ≤ i ∧ i < 72 → u (o + word i) = t (o + word i)) :
    TapData m wit n k size o u := by
  have at_ (off l : Nat) (fits : off + l ≤ 28 ∨ 60 ≤ off ∧ off + l ≤ 72) :
      readLE u (o + word off) l = readLE t (o + word off) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [readLE, readLE, ih (by omega)]
      have := same (off + l) (by omega)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [show u (o + word off + BitVec.ofNat 64 l) = t (o + word off + BitVec.ofNat 64 l) from
        this]
  have zero := at_ 0 8 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero _] at zero
  refine ⟨(at_ 24 4 (by decide)).trans h.position, (at_ 60 4 (by decide)).trans h.budget,
    (at_ 64 1 (by decide)).trans h.flag, h.annex.imp (fun a => ⟨a.1, zero.trans a.2⟩)
      fun ⟨a, b, c, one, two, three⟩ => ⟨a, b, c, zero.trans one,
        (at_ 8 8 (by decide)).trans two, (at_ 16 8 (by decide)).trans three⟩⟩

/-- Every run stores the leaf hash. -/
theorem treeAdded
    (h : TreeAsked G.p lib G.H I G.start G.g G.vm wit (384 + d) below e fee most more witness
      inputs key control script)
    (sub : ∀ x, I x → G.I x ∧ ¬Hits (G.vm + 432, 8) x)
    (stage : Stage G ⟨f + word 384, 384 + d, 48⟩ G.start)
    (whole : GoOwned G.p G.H ⟨f + word 384, 384 + d, 48⟩ (fun _ => False) G.vm 440 G.start)
    (field : GoOwned G.p G.H ⟨f + word 384, 384 + d, 48⟩ G.I (dataField G.vm).1 8 G.start)
    (guard : ∀ x, Hits (G.g + 16, 8) x → 440 ≤ (x - G.vm).toNat)
    (away : ∀ x, Hits (dataField G.vm) x → Outside (home G) x)
    (cached : writerAssert.Cached G.p G.H G.start) (early : earlyVerdict key control script = none)
    (rich : treeCost G.H fee more control + leafCost G.H fee ≤ G.H.room G.start)
    (mem : s.mem = G.start) (pc : s.pc = verify) (stack : s.regs 2 = f + word 384)
    (thread : s.regs 27 = G.g) (ret : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (args : s.regs 10 = G.vm ∧ s.regs 11 = wit ∧ s.regs 12 = word witness.length ∧
      s.regs 13 = word room)
    (next : ∀ t o text total size, script.length ≤ size → size < 2 ^ 63 →
      (Span (Multisig.Seen G.p I) text script.length ∧
        ∀ i (h : i < script.length), G.start (text + word i) = script[i].toBitVec) →
      TreeAdded G f d (treeCost G.H fee more control + leafCost G.H fee)
        (tapFrame link G.vm wit total room text script.length size
          ((stripAnnex witness).length - 2)) wit witness.length (stripAnnex witness).length
        script o t → Served G.p lib post t) :
    Served G.p lib post s := by
  obtain ⟨p, H, g, IG, start, vm, main, rows⟩ := G
  obtain ⟨_, r, m⟩ := s
  dsimp only at h sub stage whole field guard away cached rich mem pc stack thread args next ⊢
  subst mem pc
  have base : f + word 384 - word 384 = f := BitVec.add_sub_cancel _ _
  have fr : GoFrame p H ⟨f + word 384, 384 + d, 40⟩ g IG m m :=
    stage.frame.enter le_rfl (show 40 ≤ 48 by decide)
  have own : GoOwned p H ⟨f + word 384, 384 + d, 40⟩ (fun _ => False) vm 440 m :=
    whole.enter stage.frame le_rfl (show 40 ≤ 48 by decide)
  have mine : GoOwned p H ⟨f + word 384, 384 + d, 40⟩ (Around H (f + word 384) (384 + d) vm m)
      vm 440 m := { own with apart := fun _ mem => mem.apart }
  have around : GoFrame p H ⟨f + word 384, 384 + d, 40⟩ g
      (Around H (f + word 384) (384 + d) vm m) m m := { fr with
    guard := ⟨fr.guard.1, fr.guard.2.1, fr.guard.2.2.1, fun i lt =>
      ⟨fr.safe _ (fr.guard.2.2.2 i lt), fr.off _ (fr.guard.2.2.2 i lt),
        guard _ (hits_offset lt)⟩⟩
    off := fun _ mem => mem.off
    same := fun _ _ => rfl
    safe := fun _ mem => mem.safe }
  -- The engine still has its fields, and the inputs lie around it.
  have small := whole.read.1
  have wide : ∀ x, I x → Wide (Around H (f + word 384) (384 + d) vm m) vm x := fun x mem => by
    obtain ⟨one, last⟩ := sub x mem
    by_cases low : (x - vm).toNat < 424
    · exact .inr low
    refine .inl ⟨fr.safe x one, fr.off x one, Nat.le_of_not_lt fun high => ?_⟩
    have tap := field.apart x one
    dsimp only [dataField, Hits, word] at tap last
    bv_omega
  obtain ⟨two, le, at1, at2⟩ := split_items h.split
  obtain ⟨lt2, eq2⟩ := List.getElem?_eq_some_iff.mp at2
  have slice := h.items _ lt2
  have limit := h.sizes _ lt2
  rw [eq2] at slice
  have row : lastRow wit ((stripAnnex witness).length - 1) =
      wit + word (24 * ((stripAnnex witness).length - 2)) := by
    rw [lastRow, show (stripAnnex witness).length - 1 - 1 = (stripAnnex witness).length - 2 by
      omega]
  rw [← row] at slice limit
  refine treeRuns (s := ⟨verify, r, m⟩) (Q := Around H (f + word 384) (384 + d) vm m) h wide
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl stack thread ret even
    ⟨args.1, args.2.1, args.2.2.1⟩ around cached mine (by dsimp only; omega)
    (fun t o _ u ok some_ => absurd (early.symm.trans some_) nofun)
    fun t o fill u _ rest ready => ?_
  have spent := spentOf fill fr rest
  have at0 (i : Nat) : (o + word i - o).toNat = i % 2 ^ 64 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  -- The new object lies outside of the whole stack area.
  have clear : ∀ i < 72, (⟨f + word 384, 384 + d, 40⟩ : StackArea).Off (o + word i) ∧
      ((o + word i).toNat < H.floor ∨ (f + word 384).toNat ≤ (o + word i).toNat) := fun i lt => by
    have off := fill.new.off.2 i lt
    have near : (⟨f + word 384, 384 + d, 40⟩ : StackArea).Off (o + word i) := by
      change (⟨f + word 384 - word 384, 384 + d - 384, 424⟩ : StackArea).Off (o + word i) at off
      dsimp only [StackArea.Off] at off ⊢
      rw [show f + word 384 - word 384 - word (384 + d - 384) = f + word 384 - word (384 + d) by
        rw [base, show 384 + d - 384 = d by omega, word, word, word, BitVec.ofNat_add]
        bv_omega] at off
      omega
    refine ⟨near, ?_⟩
    have held := fr.held.deep
    have place : (o + word i).toNat < H.floor ∨ (f + word 384 - word 384).toNat ≤
        (o + word i).toNat := (fill.new.safe.2 i lt).high
    have wall := (f + word 384).isLt
    have here := (o + word i).isLt
    unfold StackArea.Off at near
    dsimp only at held near place
    rw [StackArea.below_nat (by omega)] at place
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at near
    by_contra! bad
    have : (H.floor : Nat) ≤ (o + word i).toNat := bad.1
    omega
  have free : ∀ i < 72, ¬H.live m (o + word i) := fun i lt live => by
    have low := fill.new.apart _ ⟨⟨live, (fill.new.safe.2 i lt).user, (clear i lt).2⟩,
      (clear i lt).1, fill.place.2.2.flip i lt⟩
    rw [at0] at low
    omega
  have used : ∀ i < 72, H.live u.mem (o + word i) := fun i lt =>
    rest.grown.live _ (fill.new.safe.2 i lt).live
  have S := tapStage (G := ⟨p, H, g, IG, m, vm, main, rows⟩) stage spent field away free used
  have heldU : readLE u.mem (vm + 424) 8 = o :=
    (Taproot.read_kept (P := Hits (dataField vm)) (fun x hit => rest.frame.same x (.inl (.inr (by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      change (vm + word 424 + word i - vm).toNat < 440
      dsimp only [word] at lt ⊢
      bv_omega)))) ⟨field.read.1, fun i lt => hits_offset lt⟩).trans fill.held
  have same0 : ∀ x, I x → u.mem x = m x := fun x mem =>
    (rest.frame.same x (.inl ((wide x mem).imp_right fun h => Nat.lt_trans h (by decide)))).trans
      (fill.same x (wide x mem))
  have more_ : ∀ x, I x → IG x ∨ TapInput vm o x := fun x mem => .inl (sub x mem).1
  have words : FrameWords u.mem f (tapFrame link vm wit (readLE u.mem (f + word 408) 8).toNat room
      (readLE m (lastRow wit ((stripAnnex witness).length - 1)) 8) script.length
      (readLE m (lastRow wit ((stripAnnex witness).length - 1) + 16) 8).toNat
      ((stripAnnex witness).length - 2)) := by
    have holds := ready.locals.holds
    dsimp only at holds
    rw [args.2.2.2, base] at holds
    simp only [Segwit.Holds, List.forall_mem_cons] at holds
    obtain ⟨a, b, c, d, e, f', g', h', -⟩ := holds
    have same (w : Word) : word w.toNat = w := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [FrameWords, tapFrame, kept, List.cons_append, List.nil_append, List.forall_mem_cons,
      same]
    exact ⟨e, f', g', trivial, h', c, b, a, d, List.forall_mem_nil _⟩
  refine leafAdded (G := (⟨p, H, g, IG, m, vm, main, rows⟩ : Ground).later (TapInput vm o) u.mem)
    (d := d) (e := e) (fee := fee) (most := most) S rfl words
    (tapOwned (n := 32) (k := 28) stage ⟨fill.new.read, fill.new.write⟩
      (field.safe.mono fun _ h => h.live) free used (by decide)) (fun x hit r one => ?_) ready.pc
      (ready.stack.trans base) ready.thread
    (h.program.move more_ same0) (treeCarry h.tree more_ same0) rest.cached
    ⟨h.deep.1, by have := h.deep; omega⟩ ⟨List.mem_of_getElem? (i := 5) rfl,
      List.mem_of_getElem? (i := 6) rfl, List.mem_of_getElem? (i := 7) rfl,
      List.mem_of_getElem? (i := 1) rfl⟩ ⟨rfl, rfl⟩ heldU ⟨field.read.1, fun i lt =>
      .inr (.inr (.inr (hits_offset lt)))⟩
    ⟨by have := fill.new.read.1; omega, fun i lt => fill.new.read.2 i (by omega)⟩ ?_
    ⟨slice.room.1, limit⟩ h.short.2 ?_ fun v pc stack thread P leaf => ?_
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    have bad := free (28 + i) (by dsimp only at lt; omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at bad
    simp only [home, Ground.later, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact stage.depth.clear bad
    · exact stage.rows.clear bad
  · refine ⟨slice.span.mono fun x mem => ⟨mem.1, more_ x mem.2⟩, fun i lt => ?_⟩
    exact (same0 _ (slice.span.2 i lt).2).trans (slice.byte i lt)
  · have := spent.grown.room
    unfold treeCost at rich
    change leafCost H fee ≤ H.room u.mem
    omega
  · have far : ∀ i < 72, i < 28 ∨ 60 ≤ i → v.mem (o + word i) = u.mem (o + word i) :=
      fun i lt out => by
        refine P.spent.kept _ ⟨used i lt, (fill.new.safe.2 i lt).user, (clear i lt).2⟩
          fun q one => ?_
        rcases List.mem_cons.mp one with rfl | one
        · have := fr.held.off_high (off := 8) (n := 32) (clear i lt).1 (show 40 ≤ 40 by decide)
          rwa [show f + word 384 + word 8 = f + word (384 + 8) from BitVec.add_assoc _ _ _] at this
        · obtain rfl := List.mem_singleton.mp one
          dsimp only [leafSlot, word]
          bv_omega
    have low (i : Nat) (lt : i < 72) : u.mem (o + word i) = t.mem (o + word i) :=
      rest.frame.same _ (.inr (by
        change (o + word i - o).toNat < 72
        rw [at0]
        omega))
    refine next v o _ _ _ slice.room.1 limit ⟨slice.span, slice.byte⟩ {
      pc := pc
      stack := stack
      thread := thread
      words := P.words
      spent := ⟨spent.grown.trans P.spent.grown, fun x safe off => ?_⟩
      object := ⟨fill.new.read, fill.new.write⟩
      place := ⟨fill.place.1, fill.place.2.1⟩
      free := free
      used := fun i lt => P.spent.grown.live _ (used i lt)
      held := ?_
      data := (fill.data.moved fun i lt => low i (by omega)).moved fun i lt =>
        far i (by omega) (by omega)
      leaf := leaf }
    · refine (P.spent.kept x (safe.grown spent.grown) fun q one => ?_).trans (spent.kept x safe off)
      rcases List.mem_cons.mp one with rfl | one
      · have := off _ (.head _)
        rwa [show f + word 384 + word 8 = f + word (384 + 8) from BitVec.add_assoc _ _ _] at this
      · obtain rfl := List.mem_singleton.mp one
        refine Nat.le_of_not_lt fun hit => ?_
        obtain ⟨i, lt, rfl⟩ := Hits.offset (r := leafSlot o) hit
        have bad := free (28 + i) (by dsimp only at lt; omega)
        rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at bad
        exact bad safe.live
    · exact (Taproot.read_kept (P := Hits (dataField vm)) (fun x hit => P.same x (.inr (.inr
        (.inr hit)))) ⟨field.read.1, fun i lt => hits_offset lt⟩).trans heldU

end BtcLean.Impl.ISA.RV64.WitnessTree
