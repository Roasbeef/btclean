import BtcLean.Impl.ISA.LoopInputSlice
import BtcLean.Impl.ISA.LoopSteady

/-!
  # The engine with a witness program of a later version

  For a witness program with a version other than zero the engine has the version, the
  address and the length. btcd reads the slice of the witness, but not its items. This
  module does not depend on the architecture.

  Checked claims:
  * These facts survive the run of a script and stores outside of them.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine holds a program of the version `n`. -/
def Versioned (vm prog : Word) (size n : Nat) (m : Memory) : Prop :=
  readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word size ∧
    readLE m (vm + 384) 8 = word n

/-- The engine holds a program of the version `n` for the input `i`, whose witness has
`count` items at `wit`. -/
structure LaterInput (p : Permissions) (vm : Word) (i : Nat) (prog : Word)
    (program : List UInt8) (n : Nat) (wit : Word) (count room : Nat) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- The input and the slice of its witness. -/
  input : InputSlice p vm i wit count room I m
  /-- The fields of the engine. -/
  fields : Versioned vm prog program.length n m
  /-- The program has an address, and its bytes are inputs. -/
  program : prog ≠ 0 ∧ Span (Seen p I) prog program.length

/-- The flags of the engine for the checks of a later version. -/
theorem later_flags (flags : Script.Flags) : Spend.flagWord flags &&& 8192 = 0 ∧
    (flags.taproot = false → Spend.flagWord flags &&& 65536 = 0) := by
  cases flags
  decide +revert +kernel

variable {p : Permissions} {vm prog wit : Word} {i n count room : Nat} {program : List UInt8}
  {I J : Word → Prop} {m heap : Memory} {j : Job} {w w' : Turn} {need cost : Nat}

/-- The facts need only the inputs and three fields of the engine. -/
theorem LaterInput.steady (h : LaterInput p vm i prog program n wit count room I m)
    (fits : vm.toNat + 440 ≤ 2 ^ 64) (same : ∀ x, I x → J x ∧ heap x = m x)
    (last : ∀ x, Hits (vm + 384, 32) x → heap x = m x) :
    LaterInput p vm i prog program n wit count room J heap := by
  have base : (vm + 384).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (384 : Word).toNat = 384 by decide]
    omega
  have at_ (off : Nat) (inner : off + 8 ≤ 32) :
      readLE heap (vm + (384 + word off)) 8 = readLE m (vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part last base inner
  exact ⟨h.input.steady same, ⟨(at_ 8 (by decide)).trans h.fields.1,
    (at_ 16 (by decide)).trans h.fields.2.1, (at_ 0 (by decide)).trans h.fields.2.2⟩,
    h.program.1, h.program.2.mono fun x s => ⟨s.1, (same x s.2).1⟩⟩

/-- The facts survive the run of a script. -/
theorem LaterInput.went (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    LaterInput j.p j.pl.vm i prog program n wit count room w'.I heap := by
  have last (off : Nat) (inner : 384 ≤ off ∧ off + 8 ≤ 384 + 48 ∧ 384 + 48 ≤ 440) :
      readLE heap (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 :=
    went.rest_read h (o := 384) (k := 48) off 8 (by simp [restWords, word]) inner
  exact {
    input := A.input.steady fun x mem =>
      ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩
    fields := ⟨(last 392 (by decide)).trans A.fields.1, (last 400 (by decide)).trans A.fields.2.1,
      (last 384 (by decide)).trans A.fields.2.2⟩
    program := ⟨A.program.1, A.program.2.mono fun x s => ⟨s.1, (went.inputs x).mpr (.inl s.2)⟩⟩ }

end BtcLean.Impl.ISA.Loop
