import BtcLean.Impl.ISA.Spend.KeyHashLaxFour
import BtcLean.Impl.ISA.Spend.LegacyHashLaxVerdicts

/-!
  # Four returned verdicts on maximum-length lax signatures

  The fixtures include both signing branches. A 520-byte signature
  can pass without meeting the strict encoding rule. Invalid scalars
  and malformed lengths also reach actual public returns.

  Checked claims:
  * Both btcd and both Core calls agree on all four lax signatures.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The measured 520-byte push, its method byte and the four
return states belong to the same transaction and result. -/
def LaxObserved (f : Fixture) (method : UInt8) (ok : Bool) : Prop :=
  LaxExample f method ok ∧
  ∀ choices : X86.Verify.SequencePool.KeyHash.LegacyScratch, ∃ rv x rc xc,
    TwoPushPaths f.tx 2 f.input f.hash f.signature f.key
      (LaxKeyPaths pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature f.key
        method choices) ok rv x rc xc ∧ FourObserved f.hash f.key ok rv x rc xc

/-- Each full-size example reaches four public returns with the
selected Boolean and method, for every signing scratch assignment. -/
theorem LaxExample.observed {f : Fixture} {method : UInt8} {ok : Bool}
    (h : LaxExample f method ok) : LaxObserved f method ok := by
  refine ⟨h, ?_⟩
  obtain ⟨⟨_, weight, member⟩, ordered, spent, _, _, last, _, _, result⟩ := h
  obtain ⟨actual, read, paths⟩ := agree_p2pkh_four_of_weight faithful_example weight member
    ordered f.selected spent f.seq f.pk f.size
  rw [Option.some.inj (read.symm.trans last), result] at paths
  exact paths

/-- All four callers accept the two signed lax encodings and
reject both the group order and the malformed length. -/
theorem lax_returns :
    LaxObserved laxAll 1 true ∧ LaxObserved laxSingle 0x83 true ∧
    LaxObserved laxOrder 1 false ∧ LaxObserved laxMalformed 0x83 false := by
  obtain ⟨a, b, c, d⟩ := lax_examples
  exact ⟨a.observed, b.observed, c.observed, d.observed⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
