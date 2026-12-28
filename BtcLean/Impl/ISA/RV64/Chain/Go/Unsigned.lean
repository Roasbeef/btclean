import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs

/-!
  # A network of btcd without a signet challenge on RV64

  checkBlockContext checks a signature of each block if the parameters of the network have a
  signet challenge. The theorems about it assume that there is none. That is so for mainnet,
  testnet and regtest.

  Checked claims:
  * `Extends.unsigned`: it stays so with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The network of the chain at `b` has no signet challenge. -/
structure Unsigned (G : Program) (S : Given) (b : Word) : Prop where
  /-- The pointer of the challenge can be read. -/
  shown : Shown G.p.readable 8 (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- No function changes it. -/
  own : Within S.I (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- It is nil. -/
  nil : readLE S.start (readLE S.start (b + 48#64) 8 + 80#64) 8 = 0#64

/-- More inputs keep it. -/
theorem Extends.unsigned {G : Program} {S S' : Given} {b : Word} (e : Extends S S')
    (field : Within S.I (b + 48#64, 8)) (h : Unsigned G S b) : Unsigned G S' b where
  shown := by rw [e.read field]; exact h.shown
  own := by rw [e.read field]; exact e.within h.own
  nil := by rw [e.read field]; exact (e.read h.own).trans h.nil

end BtcLean.Impl.ISA.RV64.Go
