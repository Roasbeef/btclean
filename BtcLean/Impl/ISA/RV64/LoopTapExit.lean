import BtcLean.Impl.ISA.LoopTapRule
import BtcLean.Impl.ISA.RV64.LoopProgramExit
import BtcLean.Impl.ISA.RV64.LoopTapLeaf

/-!
  # A tapscript in btcd's loop on RV64

  This module joins the steps from the end of the locking script, which leaves the output
  key, to the return of the loop, for a spend by a script path.

  Checked claims:
  * `tap_exits`: the loop returns nil if and only if the locking script leaves a true item on
    top, no item for the tapscript is longer than 520 bytes, and the tapscript runs with the
    BIP342 budget and leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext tapleafHash witnessSerializedSize)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link prog wit o : Word}
  {I : Word → Prop} {items : List Item} {S : Scripts} {r : Nat → Word} {t : State}
  {witness inputs : List (List UInt8)} {key control script : List UInt8} {spend : SpendContext}
  {i room cap cost below e fee most more small depth fee' turn copy : Nat}
  {rs : List (Word × Nat)} {good : Prop}

/-- What the memory holds while a tapscript runs: the premises of all opcodes, and the record
of the script path at `o`. -/
def tapExtra (j : Job) (o : Word) (spend : SpendContext) (witness : List (List UInt8))
    (script : List UInt8) (most : Nat) (I : Word → Prop) (m : Memory) : Prop :=
  j.extra I m ∧
    LeafGiven j.p I m j.pl.vm o spend (annex? witness) (tapleafHash 0xc0 script) most

/-- These facts depend only on the inputs. -/
theorem tapExtra_steady (j : Job) (o : Word) (spend : SpendContext) (witness : List (List UInt8))
    (script : List UInt8) (most : Nat) (I J : Word → Prop) (m heap : Memory)
    (h : tapExtra j o spend witness script most I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    tapExtra j o spend witness script most J heap :=
  ⟨j.steady _ _ _ _ h.1 same, h.2.steady same⟩

/-- The loop for a tapscript with the record of the script path at `o`. The script is at
`text`, and it is the last one of the list at `arr`. -/
def _root_.BtcLean.Impl.ISA.Loop.Job.leaf (j : Job) (o : Word) (spend : SpendContext)
  (witness : List (List UInt8))
    (most : Nat) (arr text : Word) (size : Nat) (script : List UInt8) : Job :=
  (j.tapped o).last .tapscript (spend.signatureChecker (annex? witness)
    (some (tapleafHash 0xc0 script))) (tapExtra j o spend witness script most)
    (tapExtra_steady j o spend witness script most) arr text size script

/-- The changes after the store of the pointer, as changes of the memory before. The object
was free before the call. -/
theorem Over.untapped (h : Ready (j.under 256) w m) (old : j.ctx.sigVersion ≠ .tapscript)
    (grown : j.H.Grown cost m heap) (free : ∀ i < 72, ¬j.H.live heap (o + word i))
    (L : Over (j.tapped o) w link (rs ++ stretchWords (j.tapped o) w ++ tapWords o .tapscript) good
      (Loop.tapped j.pl.vm o m) t) :
    Over j w link (rs ++ stretchWords j w) good m t := by
  obtain ⟨price, spent⟩ := L.spent
  have first : j.H.Grown 0 m (Loop.tapped j.pl.vm o m) := h.tap_grown
  have words : stretchWords (j.tapped o) w = stretchWords j w := by
    revert old
    simp only [stretchWords, cells, Job.tapped]
    cases j.ctx.sigVersion <;> simp [tapWords]
  rw [words] at spent
  refine ⟨L.pc, L.stack, L.thread, L.verdict, 0 + price, first.trans spent.grown,
    fun x safe off => ?_⟩
  have away : ¬Hits (j.pl.vm + 424, 8) x := Nat.not_lt.mpr
    (off (j.pl.vm + 424, 8) (List.mem_append_right _ (by simp [stretchWords, stillWords])))
  rw [← tapped_away (o := o) (m := m) away]
  refine spent.kept x (safe.grown first) fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact off q mem
  refine Nat.le_of_not_lt fun hit => ?_
  have inside : ∃ i < 72, x = o + word i := by
    simp only [tapWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> obtain ⟨i, lt, rfl⟩ := Hits.offset hit
    · exact ⟨24 + i, by dsimp only at lt; omega, by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
    · exact ⟨60 + i, by dsimp only at lt; omega, by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
  obtain ⟨i, lt, rfl⟩ := inside
  exact free i lt (grown.live _ safe.live)

/-- The final check of a spend with a tapscript. The flag in the record says that the script
ran. -/
theorem rules_tap (e : Engine j.p w.I j.ctx j.pl m) (same : ∀ x, w.I x → heap x = m x)
    (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (mode : j.pl.tap ≠ 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 1)
    (object : Span j.p.readable j.pl.tap 72) (flag : readLE heap (j.pl.tap + 64) 1 = 0) :
    FinalCheck.Rules j.p j.pl.vm 1 heap true := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (e.read.field 384 48 (by decide)).1 fits
  have first (x : Word) (hit : Hits (j.pl.vm, 128) x) : heap x = m x := by
    obtain ⟨i, lt, rfl⟩ := Hits.offset hit
    exact same _ ((e.fixed (j.pl.vm, 128) (.head _)).2 i lt)
  have tap : readLE heap (j.pl.vm + 424) 8 = j.pl.tap := (part 40 (by decide)).trans e.tap
  have version : readLE heap (j.pl.vm + 384) 8 = 1 := (part 0 (by decide)).trans mode.2.2
  refine ⟨rfl, flags_clean e first, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
    .inr ⟨tap.trans_ne mode.1, version.trans_ne (by decide), ?_, by rw [tap]; exact flag⟩⟩
  rw [tap]
  have := object.field 64 1 (by decide)
  exact ⟨Nat.mod_one _, this⟩

/-- From the end of the locking script to the return of the loop. -/
theorem tap_exits (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib small depth fee' turn copy)
    (steps : ∀ o arr text size, arr.toNat % 8 = 0 →
      StepNeeds (j.leaf o spend witness most arr text size script) lib)
    (V : WitnessHeld j.p j.pl.vm i prog key wit items room w.I m)
    (same : (items.map Item.bytes).reverse = witness) (slim : inputs.length ≤ 1000)
    (P : readLE m (j.pl.vm + 392) 8 = prog ∧ readLE m (j.pl.vm + 384) 8 = 1)
    (free : Spare j w cap m) (h : Ready (j.under 256) w m) (old : j.ctx.sigVersion ≠ .tapscript)
    (done : w.pos = j.ctx.script.length) (top : 48 ≤ w.a.top) (closed : w.st.conditions = [])
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (asked : ∀ heap, (∀ x, w.I x → heap x = m x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) →
      TreeAsked j.p lib j.H I heap w.g j.pl.vm wit (384 + (w.a.depth - 640)) below e fee most more
        witness inputs key control script)
    (sub : ∀ x, I x → w.I x ∧ ¬Hits (j.pl.vm + 432, 8) x)
    (guard : ∀ x, Hits (w.g + 16, 8) x → 440 ≤ (x - j.pl.vm).toNat)
    (early : earlyVerdict key control script = none) (parsed : Spend.Parses script)
    (base : ∀ I m, j.extra I m → LeafBase j.p I m j.pl.vm spend most) (null : ¬j.p.readable 0)
    (short : ∀ a, annex? witness = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (weight : witnessSerializedSize witness + 50 < 2 ^ 31)
    (rich : script.length * j.fee + j.reserve script.length (witnessSerializedSize witness + 50) +
      3 * j.H.charge 24 + (3 * j.H.charge 24 +
      leafPrice j.H fee more control + (WitnessKeyHash.payCost j.H + (j.H.charge 96 +
        j.H.charge 24 + copy + j.H.charge 24))) ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (TapRule j.ctx spend witness inputs script w.st.stack) m)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have three : 3 * j.H.charge 24 = j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) := by omega
  have some : readLE m (j.pl.vm + 392) 8 ≠ 0 := by rw [P.1]; exact V.some.1
  have enough : w.spare ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  refine (tests N C h (by omega) closed last tap ⟨.inl ⟨kind.1, kind.2 _ _ h.extra⟩, some⟩
    (by omega) stack thread self keeps hold).bind fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc1, sp1, g1, zero, M, listed, its, _, few, held⟩
  · exact .done (broke.wider (fun q one => List.mem_append_right _ (turn_stretch one))
      (iff_of_false id fun yes => no yes.1))
  dsimp only at pc1 sp1 g1 zero M listed held
  subst pc1
  have V1 := V.steady fun x mem => ⟨mem, M.same x mem⟩
  have T := asked m1 M.same M.fields
  have long : items.length = witness.length := by
    rw [← same, List.length_reverse, List.length_map]
  refine Served.block (M.reads V1.sliced zero sp1 g1)
    fun ⟨_, r2, m2⟩ ⟨pc2, ret, sp2, g2, a0, a1, a2, a3, mem2⟩ => ?_
  dsimp only at pc2 ret sp2 g2 a0 a1 a2 a3 mem2
  subst pc2 mem2
  refine (M.taps free listed Q V1 same slim P old done held.1 few top T sub guard early (by
      have := M.spent.grown.room
      omega) ret sp2 g2 ⟨a0, a1, by rw [a2, long], a3⟩).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, o, R, out⟩ => ?_
  dsimp only at pc3 sp3 g3 R out
  subst pc3
  have N' : EndNeeds (j.tapped o) lib S :=
    ⟨N.code, N.loop, N.clear, N.box, N.deep, N.few, N.version, N.entry, N.parsed⟩
  have back {t : State} {good : Prop}
      (L : Over (j.tapped o) w link (spareRows j.pl cap ++ stretchWords (j.tapped o) w ++
        tapWords o .tapscript) good (Loop.tapped j.pl.vm o m) t) :
      Over j w link (spareRows j.pl cap ++ stretchWords j w) good m t :=
    L.untapped h old M.spent.grown R.free
  rcases out with ⟨bad, ⟨x, mem, long⟩, M3⟩ | ⟨good, fits, J, arr, text, size, rest, bytes, new, D⟩
  · have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
    refine (M3.breaks N' (r := r3) (Stepping.program_fails M3.frames.step.2.2 M3.frames.step.1 bad
      sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      g3 bad).mono fun t broke => back (broke.wider (fun q one => ?_)
        (iff_of_false id fun rule => ?_))
    · refine List.mem_append_left _ ((List.mem_append.mp one).elim (List.mem_append_left _)
        fun one => List.mem_append_right _ (turn_stretch one))
    · have := rule.2.2.1 x mem
      omega
  obtain ⟨D', own⟩ := D.widen M old R new
  have M3 := D'.passing
  obtain ⟨read3, _, align3⟩ := M3.frames.spans
  refine Served.block (Stepping.program_passes M3.frames.step.2.2 M3.frames.step.1 good read3
    align3 sp3 M3.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  have S' : Spare (j.tapped o) w cap (Loop.tapped j.pl.vm o m) := by
    have S1 := Spare.tapped (j := j.under 256) (o := o)
      ⟨free.header, free.table, free.records, free.space, free.extra⟩ h old
    exact ⟨S1.header, S1.table, S1.records, S1.space, S1.extra⟩
  have R' := h.tapped (o := o) old free.table.1 done
  have two : readLE (Loop.tapped j.pl.vm o m) (j.pl.vm + 392) 8 ≠ 0 :=
    (h.tap_field (j := j.under 256) (o := o) (heap := m) (off := 392) (k := 8) (by decide)
      (by decide)).trans_ne some
  have one : readLE (Loop.tapped j.pl.vm o m) (j.pl.vm + 384) 8 = 1 :=
    (h.tap_field (j := j.under 256) (o := o) (heap := m) (off := 384) (k := 8) (by decide)
      (by decide)).trans P.2
  have mode : ∀ op, Mode (Loop.tapped j.pl.vm o m) (j.tapped o).pl op .tapscript :=
    fun _ => ⟨R.place.2, two, one⟩
  have old_ : ∀ x, w.I x → m4 x = m2 x := fun x mem =>
    (M3.same x mem).trans ((h.tap_inputs (j := j.under 256) mem).trans (M.same x mem).symm)
  have all : j.extra (fun x => w.I x ∨ J x ∨ tapInputs o x) m4 :=
    j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, (old_ x mem).trans (M.same x mem)⟩
  have leaf : tapExtra j o spend witness script most (fun x => w.I x ∨ J x ∨ tapInputs o x) m4 :=
    ⟨all, R.given (base _ _ all) null T.items
      (fun x mem => ⟨.inl (sub x mem).1, old_ x (sub x mem).1⟩) (fun x mem => .inr (.inr mem))
      short⟩
  have record := R.record T.items (J := fun x => w.I x ∨ J x ∨ tapInputs o x) (by
      have := T.rows.1
      omega) (fun x mem => .inr (.inr mem)) weight (rest.map Item.bytes)
  refine Served.block (D'.begins S'.extra N' (by omega) closed (v := .tapscript)
    (c := spend.signatureChecker (annex? witness) (Option.some (tapleafHash 0xc0 script)))
    (weight := witnessSerializedSize witness + 50) (extra := tapExtra j o spend witness script most)
    (steady := tapExtra_steady j o spend witness script most) mode (fun _ _ => And.left) own record
    leaf parsed (spare := 3 * j.H.charge 24) (by
      have : Job.hoard _ _ _ ≤ _ :=
        ((j.leaf o spend witness most arr text size script).hoard_reserve
          (weight := witnessSerializedSize witness + 50) (n := w.room))
      change script.length * j.fee + (j.leaf o spend witness most arr text size script).hoard
        ((witnessSerializedSize witness + 50 : Nat) : Int) w.room + _ + _ ≤ _
      change _ ≤ j.reserve script.length _ at this
      omega) self4 sp4 (g4.trans g3))
    fun t ⟨begun, fresh, spent⟩ => ?_
  obtain ⟨kept, _, _, fields⟩ := R'.spread S'.extra spent
  refine (begun.exits R'.area.1 (fun _ _ => And.left) spent
    (fun _ => steps o arr text size D.entry.1) N' C top
    (.inl ⟨by change j.pl.count = 2; omega, kind.2⟩) le_rfl
    fun heap one_ two_ => ?_).mono fun u L => back (L.wider (fun _ => id) ?_)
  · refine rules_tap R'.holds.engine (fun x mem => (one_ x (.inl mem)).trans (kept x mem))
      (fun x mem => (two_ x mem).trans (fields x mem)) ⟨R.place.2, two, one⟩ R.object.1
      ?_
    refine (read_first (n := 1) (fun x hit => ?_) (by have := R.object.1.1; bv_omega) le_rfl).trans
      R.data.flag
    have mem : w.I x ∨ J x ∨ tapInputs o x := .inr (.inr (.inr (.inr hit)))
    exact (one_ x mem).trans (fresh x mem)
  · rw [bytes]
    exact ⟨fun clean => ⟨yes, by rw [← bytes, List.length_map]; exact D.few, fits, clean⟩,
      fun rule => rule.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Loop
