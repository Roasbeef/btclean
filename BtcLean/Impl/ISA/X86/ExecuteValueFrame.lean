import BtcLean.Impl.ISA.X86.ExecuteValueInvoke

/-!
  # The x86-64 byte parser frame

  Checked claims:
  * The eleven spills and the new call link lie in a single 200-byte
    region including the parser and encoding check.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

/-- The parser saves its receiver, both slices and the length excluding
the hash-type byte. -/
def valueFields (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  valueSpills (valueSaved m sp r) sp (put r 2 (r 6 + (-1)))

/-- The ten word stores preparing the hash-type read leave other ranges intact. -/
theorem valueFields_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (valueFields m sp r) sp 200 := by
  iterate 10 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The parser saves the hash-type word and calls the encoding check. -/
def encodingStack (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let hashType := readLE m (r 7 + (r 6 + (-1))) 1
  let heap := storeLE 4 (valueFields m sp r) (sp + 92) hashType
  storeLE 8 heap (sp + 48) (btcdAMD64ParseBaseSigAndPubkeyBase + 269)

/-- The encoding call keeps both inputs and all memory outside its frame. -/
def EncodingCall (p : Permissions) (sp : Word) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = btcdAMD64CheckSignatureEncodingBase ∧
    t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 128 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
    t.regs 0 = s.regs 9 ∧ t.regs 3 = s.regs 7 ∧ t.regs 1 = s.regs 6 + (-1) ∧
    t.regs 7 = s.regs 8 ∧ t.mem = encodingStack s.mem sp s.regs

/-- All writes up to the encoding check are confined to this stack region. -/
theorem EncodingCall.frame (call : EncodingCall p sp s t) : Framed s.mem t.mem sp 200 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := call
  rw [eq]
  iterate 2 apply Framed.write (by decide)
  exact valueFields_framed _ _ _

end BtcLean.Impl.ISA.X86.Execute
