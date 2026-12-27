import BtcLean.Impl.ISA.LoopTapRule
import BtcLean.Impl.ISA.X86.LeafRecord
import BtcLean.Impl.ISA.X86.LoopLeafJob
import BtcLean.Impl.ISA.X86.LoopWitnessExit
import BtcLean.Impl.ISA.X86.TapTurnDeep
import BtcLean.Impl.ISA.X86.WitnessTurnAsked

/-!
  # A tapscript in btcd's loop on x86-64

  This module joins the steps from the end of the output script, which leaves the output key,
  to the return of the loop, for a spend by a script path.

  Checked claims:
  * The loop returns nil if and only if the output script leaves a true item on top, the
    tapscript starts with at most 1,000 items, none of them is longer than 520 bytes, and the
    tapscript runs with the BIP342 budget and leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTree (TreeGiven tapCost)
open BtcLean.Impl.ISA.X86.WitnessTurn (Crowded saved_tapped)
open BtcLean.Script (SpendContext tapleafHash witnessSerializedSize)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link prog wit : Word} {s : State}
  {d k f less low e fee pay most more i room : Nat} {items : List Item}
  {key control script : List UInt8} {inputs : List (List UInt8)} {spend : SpendContext}

/-- The final check of a spend with a tapscript. The Taproot data says that the script ran. -/
theorem rules_leaf {I : Word → Prop} (h : Engine j.p I j.ctx j.pl m) (user : Canonical j.p)
    (same : ∀ x, I x → heap x = m x) (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (mode : j.pl.tap ≠ 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 1)
    (object : Span j.p.readable j.pl.tap 72) (mark : readLE heap (j.pl.tap + 64) 1 = 0) :
    FinalCheck.Rules j.p j.pl.vm heap true true := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (h.read.field 384 48 (by decide)).1 fits
  have tap : readLE heap (j.pl.vm + 424) 8 = j.pl.tap := (part 40 (by decide)).trans h.tap
  have version : readLE heap (j.pl.vm + 384) 8 = 1 := (part 0 (by decide)).trans mode.2.2
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
    read_first (n := 128) (fun x hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact same _ ((h.fixed (j.pl.vm, 128) (.head _)).2 o lt))
      (by have := h.read.1; omega) (by decide)
  refine ⟨?_, rfl, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
    .inr ⟨tap.trans_ne mode.1, version.trans_ne (by decide), ?_, by rw [tap]; exact mark⟩⟩
  · rw [flags, h.flags]
    cases j.ctx.flags
    decide +revert +kernel
  · rw [tap]
    exact user.read (object.field 64 1 (by decide))

/-- The heap for a tapscript of `size` bytes with `count` items and the budget `weight`, and for
the steps around it. -/
def leafBudget (j : Job) (fee more : Nat) (control : List UInt8) (count size weight : Nat) : Nat :=
  size * j.fee + j.reserve size weight + j.fee + 4 * j.H.charge 24 +
    tapCost j.H fee more control count

/-- From the end of the output script to the return of the loop. -/
theorem leaf_exits (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (L : LeafNeeds j lib f less low e fee pay most more)
    (steps : ∀ obj new text size, new.toNat % 8 = 0 → StepNeeds (leafJob j obj spend
      (items.map Item.bytes).reverse most new text size script) lib k)
    (G : TreeGiven j.p j.pl.vm i prog wit key control script inputs items room most w.I s.mem)
    (B : ∀ I m, j.extra I m →
      TapBase j.p I m j.pl.vm spend (annex? (items.map Item.bytes).reverse) most)
    (early : earlyVerdict key control script = none)
    (crowd : 1000 < inputs.length → Crowded j lib w i prog wit key control script inputs items room
      most f fee more s.mem) (parsed : Spend.Parses script)
    (weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31)
    (space : Spare j w 2 s.mem) (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top)
    (done : w.pos = j.ctx.script.length) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (canonical : link.toNat < 2 ^ 47) (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need)
    (rich : leafBudget j fee more control inputs.length script.length
      (witnessSerializedSize (items.map Item.bytes).reverse + 50) ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link [(j.pl.vm + 288, 24)] (TapRule j.ctx spend
      (items.map Item.bytes).reverse inputs script w.st.stack) s.mem) s := by
  have old : j.ctx.sigVersion ≠ .tapscript := by
    rw [N.base.1]
    decide
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold leafBudget at rich
  refine (WitnessTurn.asks N C h (fun _ mem => absurd mem List.not_mem_nil) top closed
    (.inl ⟨second.1, second.2, rfl⟩) (mark _ _ h.extra) G.input.sliced G.input.some.1
    ⟨G.names.1, G.names.2.1, G.names.2.2, space.header⟩ canonical deep (by omega) run self keeps
    hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, ⟨limit, _, _, number⟩, Y⟩
  · exact .done ((broke.congr (iff_of_false id fun rule => no rule.1)).widen nofun)
  have left := Y.between.spent.grown.room
  by_cases many : 1000 < inputs.length
  · exact (Y.overflows N.toTurnCode L (crowd many) early many ⟨second.2, limit⟩ number top canonical
      hold (by omega)).mono fun t broke => broke.congr (iff_of_false id fun rule =>
        Nat.not_le.mpr many rule.2.1)
  refine (Y.tapscript N.toTurnCode L G early (by omega) old done space ⟨second.2, limit⟩ number top
    canonical hold (by omega) (by omega)).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨⟨x, mem, long⟩, broke⟩ | ⟨short, new, obj, text, size, rest, bytes, R, V⟩
  · exact .done ((broke.congr (iff_of_false id fun rule => by
      have := rule.2.2.1 x mem
      omega)).widen nofun)
  obtain ⟨_, count, index, _⟩ := Y.known
  have few : rest.length ≤ 1000 := by
    rw [← List.length_map (f := Item.bytes), bytes]
    exact Nat.not_lt.mp many
  have ready := h.tapped (j := j.under 256) (o := obj) old space.table.1 done
  have room1 : j.H.room s.mem ≤ j.H.room (Loop.tapped j.pl.vm obj s.mem) + 0 :=
    (h.tap_grown (j := j.under 256) (o := obj)).room
  have two : readLE (Loop.tapped j.pl.vm obj s.mem) (j.pl.vm + 392) 8 ≠ 0 :=
    (h.tap_field (j := j.under 256) (o := obj) (heap := s.mem) (off := 392) (k := 8) (by decide)
      (by decide)).trans_ne (G.names.1.trans_ne G.input.some.1)
  have one : readLE (Loop.tapped j.pl.vm obj s.mem) (j.pl.vm + 384) 8 = 1 :=
    (h.tap_field (j := j.under 256) (o := obj) (heap := s.mem) (off := 384) (k := 8) (by decide)
      (by decide)).trans G.names.2.2
  have mode : ∀ op, Mode (Loop.tapped j.pl.vm obj s.mem) (j.tapped obj).pl op .tapscript :=
    fun _ => ⟨R.place.2, two, one⟩
  have same : ∀ x, w.I x → t.mem x = s.mem x := fun x mem =>
    (V.between.steady.1 x mem).trans (h.tap_inputs (j := j.under 256) mem)
  have all : j.extra (fun x => w.I x ∨ leafInputs new obj x) t.mem :=
    j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, same x mem⟩
  have base := B _ _ all
  have saved := saved_tapped (obj := obj) (back := btcdAMD64ExecuteLoopBase + word 31) h top
  have V : WitnessTurn.Begun (j.tapped obj) w v
      (outer (Loop.tapped j.pl.vm obj s.mem) (w.a.sp - word 248)) (leafInputs new obj) new text size
      script rest _ (Loop.tapped j.pl.vm obj s.mem) t :=
    { V with between := { V.between with kept := saved.symm ▸ V.between.kept } }
  refine (WitnessTurn.begins (N.toTurnCode.tapped (obj := obj)) V
    (by change j.pl.count ≤ 3; omega) index count few parsed closed (ver := .tapscript)
    (c := spend.signatureChecker (annex? (items.map Item.bytes).reverse)
      (some (tapleafHash 0xc0 script)))
    (weight := witnessSerializedSize (items.map Item.bytes).reverse + 50)
    (extra := leafExtra j obj spend (items.map Item.bytes).reverse script most)
    (steady := leafExtra_steady j obj spend (items.map Item.bytes).reverse script most) mode
    (fun _ _ => And.left) (R.owned h old) (R.record (fun _ => .inr) weight _)
    ⟨all, base.fixed, R.signs base fun _ => id⟩ top (hold.tapped h top)
    (spare := 2 * j.H.charge 24) (by
      have : Job.hoard _ _ _ ≤ _ := (leafJob j obj spend (items.map Item.bytes).reverse most new
        text size script).hoard_reserve
          (weight := witnessSerializedSize (items.map Item.bytes).reverse + 50) (n := w.room)
      change _ + (script.length * j.fee + (leafJob j obj spend (items.map Item.bytes).reverse most
        new text size script).hoard ((witnessSerializedSize (items.map Item.bytes).reverse + 50 :
          Nat) : Int) w.room + _) ≤ j.H.room _
      change _ ≤ j.reserve script.length _ at this
      omega)).bind fun q ⟨spent, frame, goes⟩ => ?_
  change Served j.p lib _ q
  have left : j.H.room (Loop.tapped j.pl.vm obj s.mem) ≤ j.H.room q.mem +
      (2 * j.H.charge 24 + tapCost j.H fee more control inputs.length) := spent.grown.room
  have none : v.setup.rows = [] := ite_eq_right (by
    change ¬v.count < v.limit
    omega)
  rw [none] at spent goes
  obtain ⟨kept, -, -, fields⟩ := ready.spread .none spent
  have flag : readLE q.mem (obj + 64) 1 = 0 :=
    (read_first (n := 1) (fun x hit => frame.same x (.inr (.inr (.inr (.inr hit)))))
      (R.object.read.field 64 1 (by decide)).1 le_rfl).trans R.ready.mark
  refine (goes.exits ready spent frame (fun _ _ => And.left) (fun _ => steps obj new text size
    V.entry.lined) (N.toTurnCode.tapped (obj := obj)) C (.inl ⟨second.2, mark⟩) N.version top
    canonical le_rfl (by
      change j.H.charge 24 ≤ j.H.room _
      omega) fun out one_ two_ => ?_).mono fun u L => ?_
  · refine rules_leaf ready.holds.engine (N.clear _ _ h.extra).needs.slices.user
      (fun x mem => (one_ x (.inl mem)).trans (kept x mem))
      (fun x mem => (two_ x mem).trans (fields x mem)) ⟨R.place.2, two, one⟩ R.object.read ?_
    · exact (read_first (n := 1) (fun x hit => one_ x (.inr (.inr (.inr (.inr hit)))))
        (R.object.read.field 64 1 (by decide)).1 le_rfl).trans flag
  · refine ((L.untapped h old fun r mem x hit => ?_).congr ?_).widen nofun
    · have inside : ∃ i < 72, x = obj + word i := by
        simp only [tapWords, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> obtain ⟨i, lt, rfl⟩ := Hits.offset hit
        · exact ⟨24 + i, by dsimp only at lt; omega, by
            rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
        · exact ⟨60 + i, by dsimp only at lt; omega, by
            rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
      obtain ⟨i, lt, rfl⟩ := inside
      exact R.object.free i lt
    · rw [bytes]
      exact ⟨fun clean => ⟨yes, Nat.not_lt.mp many, short, clean⟩, fun rule => rule.2.2.2⟩

end BtcLean.Impl.ISA.X86.Loop
