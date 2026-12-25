import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.EngineRefusal

/-!
  # The source of spent outputs of btcd's NewEngine on RV64

  For a spend with a witness program NewEngine looks for the spent outputs. The caller gives
  no source, or it gives an object with a method that finds an output. In the second case the
  runtime allocates a table, and NewEngine calls the method once.

  Checked claims:
  * None. This file has the premises and the answers of such a run.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The caller gives a source of spent outputs. The transaction has `n` inputs, and `row` is
the record of the signed one. The method `method` answers with the output at `out`. These are
answers after the four allocations, and after the requests for the push of a redeem script. -/
structure Source (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (m : Memory) (r : Nat → Word) (n rows row method out : Word) : Prop where
  /-- The data that the lookup reads. -/
  look : LookupInput p live old m r n rows row method
  /-- The runtime allocates the table. -/
  tables : ∀ vm pair main alt s t, ViaStacks p live respond old vm pair main alt r m s →
    Rest p respond old r s t →
      GivesTable p (duringLookup live old vm pair main alt) respond t (lookup old) (r 27) n
  /-- The method returns the output. -/
  outputs : ∀ vm pair main alt s t q u, ViaStacks p live respond old vm pair main alt r m s →
    Rest p respond old r s t →
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q t u →
    GivesOutput p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m u
      (lookup old) (r 27) method (r 18) row out

/-- After the four allocations the runtime has answered the requests of `Rest`, then the
request for a table at `q` and the call of the method. -/
def SourcedAt (p : Permissions) (live : Word → Prop) (respond : State → Option State) (old : Word)
    (m : Memory) (r : Nat → Word) (n row method out q : Word) (s t : State) : Prop :=
  ∃ vm pair main alt u v, Rest p respond old r s u ∧
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q u v ∧
    ViaFetch p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m
      (lookup old) (r 27) method (r 18) row out v t

/-- The same for a table at any place. -/
def Sourced (p : Permissions) (live : Word → Prop) (respond : State → Option State) (old : Word)
    (m : Memory) (r : Nat → Word) (n row method out : Word) (s t : State) : Prop :=
  ∃ q, SourcedAt p live respond old m r n row method out q s t

end BtcLean.Impl.ISA.RV64.NewEngine
