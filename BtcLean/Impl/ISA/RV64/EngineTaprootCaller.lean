import BtcLean.Impl.ISA.RV64.EngineSource
import BtcLean.Impl.ISA.RV64.EngineTabled
import BtcLean.Impl.ISA.RV64.EngineTaprootBase
import BtcLean.Impl.ISA.RV64.EngineTaprootTools

/-!
  # What a Taproot spend needs from the caller on RV64

  The caller gives the hashes of the transaction and a source of spent outputs. NewEngine puts the
  answer of the source into a table, and the signature hash of a Taproot spend reads this table.

  Checked claims:
  * `TaprootCaller.base`: the new engine has the arguments of the signature hash for every
    hash type.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (Given)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The inputs of Execute after a lookup. The entry of the signed input in the table at `q` is
an input besides the older ones. -/
def withCell (r : Nat → Word) (q : Word) (I : Word → Prop) (x : Word) : Prop :=
  I x ∨ Hits (cell r q, 8) x

/-- The arguments of the signature hash as the caller of NewEngine knows them. The table of
spent outputs is at `q` and has `n` entries. -/
def tableArgs (r : Nat → Word) (q n : Word) (kind : UInt8) :
    ISA.Taproot.Args :=
  ⟨r 17, kind.toUInt32, r 13, r 14, q, n⟩

/-- What the caller of NewEngine provides in addition for a Taproot output. The source of
spent outputs answers with the output at `out` for the signed one of `n` inputs. -/
structure TaprootCaller (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea)
    (room : Nat) (m : Memory) (r : Nat → Word) (old script len cap n row method out : Word)
    (ctx : SpendContext) (items : List Item)
    (cost inner fee need big spare e call most more : Nat) : Prop
    extends TaprootTools p lib H I m (r 27) (r 16) items cost inner fee need big spare e call most
      more where
  /-- The locking script has an address. -/
  present : r 10 ≠ 0
  /-- The arguments of the signature hash. The table has the answer of the source. -/
  given : ∀ q, Allocated p live (lookup old) q (8 * n.toNat) → ∀ kind,
    Given p (withCell r q I) (storeLE 8 m (cell r q) out) (tableArgs r q n kind) kind ctx.index
      ctx.spentOutputs most
  /-- For every returned engine with a table at `q`, the heap and the stack are ready for
  Execute. -/
  later : ∀ g vm pair main alt s q,
    Built false g (SourcedAt p live respond old m r n row method out q) p live respond old vm pair
      main alt r m script len cap s → Tabled p live old r n out vm q s.mem →
    Arrival p H a (r 27) (withCell r q I) vm pair main alt s.mem ∧ room ≤ H.room s.mem

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room room' i count need cost inner fee big spare e call most more : Nat} {m : Memory}
  {r : Nat → Word} {old vm pair main alt n row method out q : Word} {sig pk : List UInt8}
  {lib : Library} {flags : Script.Flags} {ctx : SpendContext} {s : State} {items : List Item}
  {hash : Bool} {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- A word that is stored equals the word in memory, byte by byte. -/
private theorem word_bytes {heap : Memory} {a : Word} (same : readLE heap a 8 = readLE m a 8) :
    ∀ i < 8, heap (a + word i) = m (a + word i) := by
  intro i lt
  have byte (m : Memory) : ((readLE m a 8) >>> (8 * i)).truncate 8 = m (a + word i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases i <;> interval_cases j <;> simp [readLE, word]
  rw [← byte heap, ← byte m, same]

/-- The new engine has the arguments of the signature hash. The inputs are those of Execute,
the entry of the table and the first 128 bytes of the engine. -/
theorem TaprootCaller.base
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : TaprootCaller p lib live I respond H a room' m r old at_.script (word sig.length)
      at_.cap n row method out ctx items cost inner fee need big spare e call most more)
    (inside : (r 14).toNat < n.toNat)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s)
    (arrival : Arrival p H a (r 27) (withCell r q I) vm pair main alt s.mem)
    (tab : Tabled p live old r n out vm q s.mem) :
    LeafBase p (coreInputs (withCell r q I) vm) s.mem vm ctx most := by
  have ret := h.rested ret
  have filled (x : Word) (mem : withCell r q I x) :
      s.mem x = storeLE 8 m (cell r q) out x := by
    rcases mem with input | own
    · refine (ret.same x input).trans (ScriptHash.byte_of_read ?_).symm
      refine (entry_apart tab.fresh inside
        ⟨by have := x.isLt; omega, fun j hj => ?_⟩).read_store _ _
      obtain rfl : j = 0 := by omega
      simpa using (h.inputs x input).1
    obtain ⟨j, lt, rfl⟩ := own.offset
    exact word_bytes (tab.entry.trans (readLE_store64 ..).symm) _ lt
  exact h.leaf_base ret arrival (fun _ => .inl) ⟨tab.slice.1, tab.slice.2.1⟩
    (fun kind => (A.given q tab.fresh kind).kept filled fun _ => id) A.short.1

end BtcLean.Impl.ISA.RV64.NewEngine
