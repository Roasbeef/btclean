import BtcLean.Impl.ISA.X86.Parse.TxFinish
import BtcLean.Impl.ISA.X86.Parse.TxForms
import BtcLean.Impl.ISA.X86.Parse.TxStart

/-!
  # Core's transaction reader on x86-64

  Checked claims:
  * `leads_readTx`: the function agrees with the decoder of the specification.
    For valid bytes the caller's shared pointer refers to an object in new
    memory that represents the transaction, with both hashes. For other bytes
    the function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt PairAt WitnessAllowed scriptRoom tx_none)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The transaction reader of Core agrees with the decoder of the specification.
The shared pointer of the caller is empty at the start. -/
theorem leads_readTx (env : ParseHost p lib H fs kind v m)
    (site : TxSite p r (readLE m (r 4) 8) a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m) (feed : StreamAt (user p) H a b size bs m)
    (pair : PairAt (user p) H (r 7) a m) (allow : WitnessAllowed (user p) (r 7) m)
    (df : Forward r) (empty : readLE m (r 6 + 8#64) 8 = 0#64)
    (room : Room H m (3 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadTxBase, r, f, m, fs⟩
      (TxParsed H r f m fs a b (r 6) size bs) := by
  refine (txStart site owns env feed pair allow df room).bind fun t done => ?_
  rcases done with ⟨q, ver, tail, found, less, at_, tls, s⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨tx_none none, thrown⟩)
  obtain ⟨pc, u, g, heap, fs'⟩ := t
  dsimp only at at_ tls s
  subst at_ tls
  obtain ⟨mid, block, u4, u3, df', ins, outs⟩ := s
  have step := mid.since
  have owns' : ReaderOwns H r a b (r 6) size 4920 4928 16 heap :=
    ⟨step.owned owns.stack, step.owned owns.object, step.owned owns.stream, step.owned owns.bytes,
      step.owned owns.pair⟩
  have empty' : readLE heap (r 6 + 8#64) 8 = 0#64 := by
    have ⟨_, _, _, _, _, three, _, five, _, _, _⟩ := site
    have same := step.copy owns.object (by simpa using ⟨five.symm, three.mono (by region)⟩)
    x_fact
  have left : Room H heap (3 * tail.length + 100 + scriptRoom) := room.after step (by omega)
  exact (txParts site owns' mid.rebase u3 u4 df' ins outs left).bind
    (txFinish site owns owns' block step empty' left feed.short found less)

end BtcLean.Impl.ISA.X86.Parse
