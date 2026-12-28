import BtcLean.Impl.ISA.RV64.CoreSecp.CompactServed
import BtcLean.Impl.ISA.RV64.CoreSecp.KeyServed
import BtcLean.Impl.ISA.RV64.CoreSecp.NormalizeServed
import BtcLean.Impl.ISA.RV64.CoreSecp.XOnlyServed

/-!
  # The memory that the linked parsers of libsecp256k1 need

  The four parsers that VerifyScript calls need their code, the code of the
  functions that they call and their constants in memory.

  Checked claims:
  * `ParsersLoaded.frozen`: this stays true while only writable bytes change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Memory)
open CoreSecp (keyProgram compactProgram normalizeProgram xonlyProgram)

/-- The code and the constants of the parsers are in memory. -/
structure ParsersLoaded (p : Permissions) (m : Memory) : Prop where
  /-- The public key parser and the functions that it runs. -/
  key : ∃ g, keyProgram.Loaded g m ∧ keyProgram.Permitted g p
  /-- The compact signature parser. -/
  compact : ∃ g, compactProgram.Loaded g m ∧ compactProgram.Permitted g p
  /-- The normalization of a signature. -/
  normalize : ∃ g, normalizeProgram.Loaded g m ∧ normalizeProgram.Permitted g p
  /-- The parser of x-only keys and the functions that it runs. -/
  xonly : ∃ g, xonlyProgram.Loaded g m ∧ xonlyProgram.Permitted g p

/-- The code stays in memory while only writable bytes change. -/
theorem ParsersLoaded.frozen {p : Permissions} {m heap : Memory} (h : ParsersLoaded p m)
    (same : Wide.Frozen p m heap) : ParsersLoaded p heap := by
  obtain ⟨g1, one, fine1⟩ := h.key
  obtain ⟨g2, two, fine2⟩ := h.compact
  obtain ⟨g3, three, fine3⟩ := h.normalize
  obtain ⟨g4, four, fine4⟩ := h.xonly
  exact ⟨⟨g1, one.frozen fine1 same, fine1⟩, ⟨g2, two.frozen fine2 same, fine2⟩,
    ⟨g3, three.frozen fine3 same, fine3⟩, ⟨g4, four.frozen fine4 same, fine4⟩⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
