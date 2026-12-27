import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.LoopCharged
import BtcLean.Impl.ISA.TapscriptKept

/-!
  # What a tapscript signs, in the state of the script loop

  A signature opcode in a tapscript reads the transaction, the outputs that it
  spends, the annex and the leaf hash. The loop keeps these bytes as inputs. The
  position of the last OP_CODESEPARATOR and the budget are cells of the loop. The
  layout is the same on both architectures.

  Checked claims:
  * The facts of the loop give the inputs of the signature check for every key
    and every signature on the stack.
  * None of these inputs lies in a place that the opcode changes.
  * The budget does not overlap the header and the rows of the main stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (TxRead.Spans TxRead.body)
open BtcLean.Impl.ISA.Taproot (EngineLeaf TapscriptCheck engineArgs parsed read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The inputs of all signatures of the tapscript with the leaf hash `leaf`. The engine is at
`vm`, the context of the script path at `x`, and a message has at most `most` bytes. -/
structure TapSigns (p : Permissions) (I : Word → Prop) (m : Memory) (vm x : Word)
    (ctx : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256) (most : Nat) : Prop where
  /-- The context can be read. -/
  read : Span p.readable x 65
  /-- The slice of the annex. -/
  record : Span (fun y => p.readable y ∧ I y) x 24
  /-- Without an annex the slice is nil. -/
  plain : annex = none → readLE m x 8 = 0
  /-- The annex. -/
  slice : ∀ a, annex = some a → readLE m x 8 ≠ 0 ∧
    SliceAt (fun y => p.readable y ∧ I y) m x a
  /-- The place of the leaf hash. -/
  hash : Span (fun y => p.readable y ∧ I y) (x + 28) 32
  /-- The leaf hash. -/
  leaf : ShaReply.argument m (x + 28) 32 = leaf.bytes
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The transaction. -/
  tx : TxRead.Spans (fun y => p.readable y ∧ I y) m (vm + 8)
  /-- It is the transaction of the context. -/
  body : ctx.tx.body = TxRead.body m (vm + 8)
  /-- The services accept the length of the annex. -/
  long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- They accept every item of the stack. -/
  items : 520 ≤ most
  /-- The arguments of the signature hash for every hash type of a signature. -/
  given : ∀ key sig kind body, parsed key sig = some (kind, body) →
    Taproot.Given p I m (engineArgs m vm kind) kind ctx.index ctx.spentOutputs most

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {vm x o : Word} {ctx : SpendContext} {annex : Option (List UInt8)} {leaf : Hash256}
  {most k : Nat} {rs : List (Word × Nat)} {j : Job} {v : Visit} {key sig : List UInt8}

/-- The inputs stay valid if their bytes stay the same. -/
theorem TapSigns.steady (h : TapSigns p I m vm x ctx annex leaf most) (fixed : Span I vm 128)
    (same : ∀ y, I y → J y ∧ heap y = m y) : TapSigns p J heap vm x ctx annex leaf most := by
  have both : ∀ y, p.readable y ∧ I y → heap y = m y := fun y h => (same y h.2).2
  have wide : ∀ y, p.readable y ∧ I y → p.readable y ∧ J y := fun y h => ⟨h.1, (same y h.2).1⟩
  have first : readLE heap x 8 = readLE m x 8 :=
    read_kept both (by simpa using h.record.field 0 8 (by decide))
  have field (off : Nat) (fits : off + 8 ≤ 128) :
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8 :=
    read_kept (fun y mem => (same y mem).2) (fixed.field off 8 fits)
  exact {
    read := h.read
    record := h.record.mono wide
    plain := fun none => first.trans (h.plain none)
    slice := fun a some =>
      have ⟨full, slice⟩ := h.slice a some
      have slice := slice.kept both (by simpa using h.record.field 0 24 (by decide))
      ⟨first.trans_ne full, { slice with span := slice.span.mono wide }⟩
    hash := h.hash.mono wide
    leaf := by
      refine Eq.trans ?_ h.leaf
      unfold ShaReply.argument
      congr 1
      funext i
      exact congrArg UInt8.ofBitVec (both _ (h.hash.2 i i.isLt))
    cache := (field 88 (by decide)).trans h.cache
    tx := (h.tx.kept both).mono fun y mem => wide y mem
    body := h.body.trans (h.tx.body both).symm
    long := h.long
    items := h.items
    given := fun key sig kind body found => by
      have args : engineArgs heap vm kind = engineArgs m vm kind := by
        have a : readLE heap (vm + 96) 8 = readLE m (vm + 96) 8 := field 96 (by decide)
        have b : readLE heap (vm + 72) 8 = readLE m (vm + 72) 8 := field 72 (by decide)
        have c : readLE heap (vm + 104) 8 = readLE m (vm + 104) 8 := field 104 (by decide)
        have d : readLE heap (vm + 112) 8 = readLE m (vm + 112) 8 := field 112 (by decide)
        rw [engineArgs, engineArgs, a, b, c, d]
      rw [args]
      exact (h.given key sig kind body found).kept (fun y mem => (same y mem).2)
        fun y mem => (same y mem).1 }

/-- The bytes that a tapscript signature opcode may not change. -/
abbrev tapKept (j : Job) (v : Visit) (m : Memory) : Word → Prop :=
  Spared j.H v.a (tapPlaces j.pl) m

/-- A place of the loop that the opcode does not change. -/
theorem owned_spared (own : GoOwned p H a I o k m) (away : Clear rs o k) :
    Span (Spared H a rs m) o k :=
  ⟨own.read.1, fun i lt => ⟨own.safe.2 i lt, own.off.2 i lt, fun r mem => away r mem i lt⟩⟩

/-- The opcode may write such a place, and the place holds none of the larger set of inputs. -/
theorem owned_out {b : StackArea} (own : GoOwned p H a I o k m) (one : (o, k) ∈ rs) :
    GoOwned p H a (Spared H b rs m) o k m :=
  { own with apart := fun _ mem => mem.2.2 _ one }

/-- The budget lies outside the header of the main stack and outside its rows. -/
theorem tap_far (g : Given j v m) (tap : j.ctx.sigVersion = .tapscript) :
    DisjointRead (j.pl.tap + 60) 4 (j.pl.vm + 288) 24 ∧
      DisjointRead (j.pl.tap + 60) 4 j.pl.main (24 * j.pl.rows) := by
  have cell (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room .tapscript)[i]? = some r) :
      (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r := by rwa [tap]
  have nine := cell 9 (r := (j.pl.tap + 60, 4)) rfl
  have apart (i : Nat) {r : Word × Nat} (ne : i ≠ 9)
      (eq : (cells j.pl v.conds v.room .tapscript)[i]? = some r) :
      Apart (j.pl.tap + 60, 4) r := by
    obtain ⟨lt, one⟩ := List.getElem?_eq_some_iff.mp nine
    obtain ⟨lt', two⟩ := List.getElem?_eq_some_iff.mp (cell i eq)
    exact one ▸ two ▸ g.holds.cell_apart lt lt' ne.symm
  have own := g.holds.owned _ (List.mem_of_getElem? nine)
  have total := (apart 1 (r := (j.pl.vm + 296, 8)) (by decide) rfl).reads
  have rows := (apart 5 (r := (j.pl.main, 24 * j.pl.rows)) (by decide) rfl).reads
  have fixed := g.stage.fixed
  refine ⟨fun i lt => ?_, rows⟩
  have split (k : Nat) (le : k ≤ i) : j.pl.vm + 288 + BitVec.ofNat 64 i =
      j.pl.vm + (288 + BitVec.ofNat 64 k) + BitVec.ofNat 64 (i - k) := by
    rw [← BitVec.add_assoc, BitVec.add_assoc (j.pl.vm + 288), ← BitVec.ofNat_add,
      Nat.add_sub_cancel' le]
  rcases Nat.lt_or_ge i 8 with low | ge
  · exact own.apart _ (fixed.1.2 i low)
  rcases Nat.lt_or_ge i 16 with mid | high
  · rw [split 8 ge]
    exact total (i - 8) (by omega)
  rw [split 16 high]
  exact own.apart _ (fixed.2.2 (i - 16) (by omega))

/-- The loop gives the inputs of the check of one signature. -/
theorem TapSigns.check
    (h : TapSigns j.p v.I m j.pl.vm j.pl.tap ctx annex leaf most) (g : Given j v m)
    (tap : j.ctx.sigVersion = .tapscript)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520) :
    TapscriptCheck j.p (tapKept j v m) m j.pl.vm j.pl.tap ctx annex
      ⟨leaf, 0, codeSeparatorPosition v.st⟩ key sig most ∧
      (∀ y, v.I y → tapKept j v m y) := by
  have holds := g.holds
  have engine := holds.engine
  have mode := g.mode
  rw [tap] at mode
  have cell (i : Nat) {r : Word × Nat} (small : i < 10)
      (eq : (cells j.pl v.conds v.room .tapscript)[i]? = some r) :
      r ∈ cells j.pl v.conds v.room j.ctx.sigVersion := by
    rw [tap]
    exact List.mem_of_getElem? eq
  have total := cell 1 (r := (j.pl.vm + 296, 8)) (by decide) rfl
  have rows := cell 5 (r := (j.pl.main, 24 * j.pl.rows)) (by decide) rfl
  have budget := cell 9 (r := (j.pl.tap + 60, 4)) (by decide) rfl
  have wide : ∀ y, v.I y → tapKept j v m y := fun y mem =>
    ⟨g.frame.safe y mem, g.frame.off y mem, fun r one => by
      simp only [tapPlaces, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · exact (holds.owned _ total).apart y mem
      · exact (holds.owned _ rows).apart y mem
      exact (holds.owned _ budget).apart y mem⟩
  -- A word that only the loop changes, or another cell.
  have kept {r : Word × Nat} (own : GoOwned j.p j.H v.a v.I r.1 r.2 m)
      (away : ∀ q ∈ cells j.pl v.conds v.room j.ctx.sigVersion, q ∈ tapPlaces j.pl → Apart q r) :
      Span (fun y => j.p.readable y ∧ tapKept j v m y) r.1 r.2 := by
    have span : Span (tapKept j v m) r.1 r.2 := owned_spared own fun q one => by
      have mine := one
      simp only [tapPlaces, List.mem_cons, List.not_mem_nil, or_false] at mine
      rcases mine with rfl | rfl | rfl
      · exact (away _ total one).reads
      · exact (away _ rows one).reads
      exact (away _ budget one).reads
    exact ⟨own.read.1, fun i lt => ⟨own.read.2 i lt, span.2 i lt⟩⟩
  have still {r : Word × Nat} (mem : r ∈ stillWords j.pl.vm) :
      Span (fun y => j.p.readable y ∧ tapKept j v m y) r.1 r.2 :=
    kept (holds.still r mem) fun q one _ => (holds.clear r mem q one).symm
  have both : ∀ y, j.p.readable y ∧ v.I y → j.p.readable y ∧ tapKept j v m y :=
    fun y mem => ⟨mem.1, wide y mem.2⟩
  have field (off k : Nat) (fits : off + k ≤ 128) :
      Span (fun y => j.p.readable y ∧ tapKept j v m y) (j.pl.vm + word off) k := by
    have mine := ((engine.fixed _ (.head _)).field off k fits).mono wide
    have read := engine.read.field off k (by omega)
    exact ⟨read.1, fun i lt => ⟨read.2 i lt, mine.2 i lt⟩⟩
  have base (b : Word) : b + word 0 = b := BitVec.add_zero _
  have program := (still (r := (j.pl.vm + 384, 32)) (by simp [stillWords])).field 0 16
    (by change 0 + 16 ≤ 32; decide)
  rw [base] at program
  have place := still (r := (j.pl.vm + 424, 8)) (by simp [stillWords])
  have position := kept (r := (j.pl.tap + 24, 4)) (holds.owned _ (cell 8 (by decide) rfl))
    fun q one own => ?_
  · obtain ⟨line, separator, _⟩ : TapHolds j.p v.I j.pl.tap v.st m .tapscript := tap ▸ holds.tap
    have flags := field 0 4 (by decide)
    rw [base] at flags
    refine ⟨{
      select := ⟨program, by rw [mode.2.2]; decide, mode.2.1, place, engine.tap, mode.1⟩
      engine := ⟨field 72 56 (by decide), h.cache, place, engine.lined.1, ?_⟩
      flags := flags
      short := ⟨short.1.trans h.items, short.2.trans h.items⟩
      body := h.body
      long := h.long
      given := fun kind body found => (h.given _ _ _ _ found).kept (fun _ _ => rfl) wide }, wide⟩
    rw [engine.tap]
    exact {
      span := by
        refine ⟨by have := h.read.1; omega, fun i lt => ⟨h.read.2 i (by omega), ?_⟩⟩
        have split (k : Nat) (le : k ≤ i) :
            j.pl.tap + BitVec.ofNat 64 i = j.pl.tap + BitVec.ofNat 64 k +
              BitVec.ofNat 64 (i - k) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
        rcases Nat.lt_or_ge i 24 with low | ge
        · exact wide _ (h.record.2 i low).2
        rcases Nat.lt_or_ge i 28 with mid | high
        · rw [split 24 ge]
          exact (position.2 (i - 24) (by change i - 24 < 4; omega)).2
        rw [split 28 high]
        exact wide _ (h.hash.2 (i - 28) (by omega)).2
      aligned := line
      plain := h.plain
      annex := fun a some =>
        have ⟨full, slice⟩ := h.slice a some
        ⟨full, { slice with span := slice.span.mono both }⟩
      position := separator.trans (by
        unfold codeSeparatorPosition
        cases v.st.codeSeparator.bind (·.tapPosition) <;> rfl)
      leaf := h.leaf
      version := rfl }
  simp only [tapPlaces, List.mem_cons, List.not_mem_nil, or_false] at own
  have fits (i : Nat) (small : i < 10) :
      i < (cells j.pl v.conds v.room j.ctx.sigVersion).length := by
    rw [tap]
    exact small
  have apart (i : Nat) {r : Word × Nat} (small : i < 10) (ne : i ≠ 8)
      (eq : (cells j.pl v.conds v.room .tapscript)[i]? = some r) :
      Apart r (j.pl.tap + 24, 4) := by
    rw [← tap] at eq
    have at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[8]? = some (j.pl.tap + 24, 4) := by
      rw [tap]
      rfl
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp eq
    obtain ⟨lt', eq'⟩ := List.getElem?_eq_some_iff.mp at_
    exact eq' ▸ holds.cell_apart lt lt' ne
  rcases own with rfl | rfl | rfl
  · exact apart 1 (by decide) (by decide) rfl
  · exact apart 5 (by decide) (by decide) rfl
  exact apart 9 (by decide) (by decide) rfl

end BtcLean.Impl.ISA.Loop
