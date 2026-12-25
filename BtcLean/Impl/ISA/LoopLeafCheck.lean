import BtcLean.Impl.ISA.LeafGiven
import BtcLean.Impl.ISA.LoopCells
import BtcLean.Impl.ISA.LoopWeighed
import BtcLean.Script.Interpreter.Signature

/-!
  # The premises of a tapscript signature check in btcd's script loop

  The proof of one signature check needs the engine and the record of the script
  path as inputs. The loop may change some of these words, so they are no inputs
  of the loop. But no signature opcode changes them. This module takes as inputs
  all bytes that a signature opcode leaves alone. The layout is the same on both
  architectures.

  Checked claims:
  * These bytes include the inputs of the loop, and they can be inputs of the
    signature check.
  * They hold everything that the signature check reads, for every state of the
    Script rule and for any key and signature of at most 520 bytes.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The bytes that a signature opcode of a tapscript leaves alone. -/
def Rest (j : Job) (v : Visit) (m : Memory) : Word → Prop :=
  Spared j.H v.a (weighedCells j.pl) m

variable {j : Job} {v : Visit} {m heap : Memory} {spend : SpendContext}
  {annex : Option (List UInt8)} {leaf : Hash256} {most : Nat} {key sig : List UInt8}

/-- The changed cells are cells of the loop. -/
theorem weighed_cell (version : j.ctx.sigVersion = .tapscript) {r : Word × Nat}
    (mem : r ∈ weighedCells j.pl) : r ∈ cells j.pl v.conds v.room j.ctx.sigVersion := by
  rw [version]
  simp only [weighedCells, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp [cells, openWords, tapWords]

/-- No input of the loop lies in the changed cells. -/
theorem Given.input_outside (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    ∀ x, v.I x → Outside (weighedCells j.pl) x := fun x mem r one =>
  (g.holds.owned r (weighed_cell version one)).apart x mem

/-- The inputs of the loop are among these bytes. -/
theorem Given.rest_input (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    ∀ x, v.I x → Rest j v m x := spared_input g.frame (g.input_outside version)

/-- These bytes can be the inputs of the opcode. -/
theorem Given.rest_frame (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    GoFrame j.p j.H v.a v.g (Rest j v m) m m := spared_frame g.frame (g.input_outside version)

/-- A word that only the loop changes is among these bytes. -/
theorem Given.rest_still (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    {r : Word × Nat} (mem : r ∈ stillWords j.pl.vm) : Span (Seen j.p (Rest j v m)) r.1 r.2 := by
  have own := g.holds.still r mem
  refine ⟨own.read.1, fun i lt => ⟨own.read.2 i lt, own.safe.2 i lt, own.off.2 i lt,
    fun q one => ?_⟩⟩
  exact (g.holds.clear r mem q (weighed_cell version one)).symm.reads i lt

/-- The position of the last OP_CODESEPARATOR is among these bytes. -/
theorem Given.rest_position (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    Span (Seen j.p (Rest j v m)) (j.pl.tap + 24) 4 := by
  have at8 : (cells j.pl v.conds v.room j.ctx.sigVersion)[8]? = some (j.pl.tap + 24, 4) := by
    rw [version]
    rfl
  have at9 : (cells j.pl v.conds v.room j.ctx.sigVersion)[9]? = some (j.pl.tap + 60, 4) := by
    rw [version]
    rfl
  have own := g.holds.owned _ (List.mem_of_getElem? at8)
  refine ⟨own.read.1, fun i lt => ⟨own.read.2 i lt, own.safe.2 i lt, own.off.2 i lt,
    fun q one => ?_⟩⟩
  simp only [weighedCells, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact (g.cells_apart (i := 1) (k := 8) rfl at8 (by decide)).reads i lt
  · exact (g.cells_apart (i := 5) (k := 8) rfl at8 (by decide)).reads i lt
  exact (g.cells_apart at9 at8 (by decide)).reads i lt

/-- Bytes that lie in one of three neighbouring ranges. -/
private theorem joined {P : Word → Prop} {b : Word} (fits : b.toNat + 60 ≤ 2 ^ 64)
    (one : Span P b 24) (two : Span P (b + 24) 4) (three : Span P (b + 28) 32) : Span P b 60 := by
  refine ⟨fits, fun i lt => ?_⟩
  have shift (k : Nat) (le : k ≤ i) :
      b + word k + BitVec.ofNat 64 (i - k) = b + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
  by_cases low : i < 24
  · exact one.2 i low
  by_cases mid : i < 28
  · exact shift 24 (by omega) ▸ two.2 (i - 24) (by omega)
  exact shift 28 (by omega) ▸ three.2 (i - 28) (by omega)

/-- The record of the script path holds the annex and the extension of the
signature hash. -/
theorem Given.leaf_context (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (known : LeafGiven j.p v.I m j.pl.vm j.pl.tap spend annex leaf most) :
    LeafContext (fun x => j.p.readable x ∧ Rest j v m x) m j.pl.tap annex
      { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition v.st } := by
  have more {b : Word} {n : Nat} (s : Span (Seen j.p v.I) b n) :
      Span (Seen j.p (Rest j v m)) b n :=
    s.mono fun x mem => ⟨mem.1, g.rest_input version x mem.2⟩
  have tap := g.holds.tap
  rw [version] at tap
  obtain ⟨line, position, -⟩ := tap
  exact {
    span := joined known.fits (more known.slice) (g.rest_position version) (more known.place)
    aligned := line
    plain := known.plain
    annex := fun a some => by
      obtain ⟨full, slice, -⟩ := known.annex a some
      exact ⟨full, { slice with span := more slice.span }⟩
    position := by
      refine position.trans ?_
      unfold codeSeparatorPosition
      cases v.st.codeSeparator.bind (·.tapPosition) <;> rfl
    leaf := known.leaf
    version := rfl }

/-- The engine holds all premises of one signature check. -/
theorem Given.leaf_check (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (known : LeafGiven j.p v.I m j.pl.vm j.pl.tap spend annex leaf most)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520) :
    TapscriptCheck j.p (Rest j v m) m j.pl.vm j.pl.tap spend annex
      { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition v.st } key sig
      most := by
  have more {b : Word} {n : Nat} (s : Span (Seen j.p v.I) b n) :
      Span (Seen j.p (Rest j v m)) b n :=
    s.mono fun x mem => ⟨mem.1, g.rest_input version x mem.2⟩
  have e := g.holds.engine
  have program := g.rest_still version (r := (j.pl.vm + 384, 32)) (by simp [stillWords])
  have pointer := g.rest_still version (r := (j.pl.vm + 424, 8)) (by simp [stillWords])
  have mode := g.mode
  rw [version] at mode
  have most520 := known.most
  have flags : Span v.I j.pl.vm 4 := by
    simpa using (e.fixed (j.pl.vm, 128) (by simp [fixedWords])).field 0 4 (by simp)
  have leafed := g.leaf_context version known
  exact {
    select := {
      program := by
        have first := program.field 0 16 (by simp)
        rwa [BitVec.add_zero] at first
      version := by rw [mode.2.2]; decide
      witness := mode.2.1
      place := pointer
      context := e.tap
      some := mode.1 }
    engine := ⟨more known.fields, known.cache, pointer, e.lined.1, by rw [e.tap]; exact leafed⟩
    flags := by
      refine ⟨flags.1, fun i lt => ⟨?_, g.rest_input version _ (flags.2 i lt)⟩⟩
      exact e.read.2 i (by omega)
    short := by omega
    body := known.body
    long := fun a some => (known.annex a some).2.2
    given := fun kind _ _ => (known.hash kind).kept (fun _ _ => rfl) (g.rest_input version) }

/-- The premises depend only on the inputs. -/
theorem _root_.BtcLean.Impl.ISA.Taproot.TapscriptCheck.kept {p : Permissions} {I : Word → Prop}
    {vm x : Word} {ext : ScriptPathExtension}
    (h : TapscriptCheck p I m vm x spend annex ext key sig most)
    (tx : TxRead.Spans (Seen p I) m (vm + 8)) (same : ∀ y, I y → heap y = m y) :
    TapscriptCheck p I heap vm x spend annex ext key sig most := by
  have both : ∀ y, p.readable y ∧ I y → heap y = m y := fun y mem => same y mem.2
  have low := read_kept both (h.select.program.field 0 8 (by decide))
  have high := read_kept both (h.select.program.field 8 8 (by decide))
  rw [show vm + 384 + BitVec.ofNat 64 0 = vm + 384 from BitVec.add_zero _] at low
  rw [show vm + 384 + BitVec.ofNat 64 8 = vm + 392 by rw [BitVec.add_assoc]; rfl] at high
  exact { h with
    select := { h.select with
      version := low.trans_ne h.select.version
      witness := high.trans_ne h.select.witness
      context := (read_kept both h.select.place).trans h.select.context }
    engine := h.engine.kept both
    body := h.body.trans (tx.body both).symm
    given := fun kind body eq => by
      rw [h.engine.args both]
      exact (h.given kind body eq).kept same fun _ => id }

/-- The premises still hold after steps that leave these bytes alone. -/
theorem Given.leaf_later (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (known : LeafGiven j.p v.I m j.pl.vm j.pl.tap spend annex leaf most)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520) (same : ∀ y, Rest j v m y → heap y = m y) :
    TapscriptCheck j.p (Rest j v m) heap j.pl.vm j.pl.tap spend annex
      { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition v.st } key sig most :=
  (g.leaf_check version known short).kept
    ((known.hash 0).kept (fun _ _ => rfl) (g.rest_input version)).tx same

end BtcLean.Impl.ISA.Loop
