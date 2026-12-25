import BtcLean.Impl.ISA.RV64.EngineLookupDone
import BtcLean.Impl.ISA.RV64.ProgramBuilt

/-!
  # NewEngine with a fetcher on btcd for RV64

  The caller passes a cache of the transaction hashes and a fetcher for spent
  outputs. For a witness program the constructor asks the runtime for a table
  and the fetcher for the output of the signed input.

  Checked claims:
  * For a witness program the constructor makes both calls and returns the
    engine with a nil error. The answer is in the table of the engine.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (BuiltWith)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {old vm pair main alt script cap n rows row method out q : Word}
  {pk program : List UInt8} {ver i count items : Nat}

/-- The entry of the signed input in the table at `q`. -/
def cell (r : Nat → Word) (q : Word) : Word := q + r 14 <<< 3

/-- NewEngine called the runtime for a table and the fetcher for the output of
the signed input. It returned the engine `vm` for the witness program at the end
of the locking script, with version `ver` and `size` bytes. The table is at `q`,
and `out` is the answer. -/
def ReturnedFetched (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap ver size : Word)
    (n row method out : Word) (q : Word) (t : State) : Prop :=
  ∃ s u before, ViaStacks p live respond old vm pair main alt r m s ∧
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q s u ∧
    ViaFetch p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m
      (lookup old) (r 27) method (r 18) row out u before ∧
    (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    BuiltWith p live old vm pair m r script cap main alt ver (r 10 + 2) size (r 12 + -2) q n n
      t ∧ readLE t.mem (cell r q) 8 = out

/-- The runtime allocates the table of the lookup. -/
def GivesTables (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (r : Nat → Word) (m : Memory) (n : Word) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond old vm pair main alt r m s →
    GivesTable p (duringLookup live old vm pair main alt) respond s (lookup old) (r 27) n

/-- The fetcher returns the output `out`. -/
def GivesOutputs (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (r : Nat → Word) (m : Memory) (n row method out : Word) : Prop :=
  ∀ vm pair main alt s q u, ViaStacks p live respond old vm pair main alt r m s →
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q s u →
    GivesOutput p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m u
      (lookup old) (r 27) method (r 18) row out

/-- On a native witness program the constructor asks for the spent output and
returns the engine that holds the program and the answer. -/
theorem returns_fetched (env : Setup p live old m)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (plain : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 2 = old + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat)
    (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) e.script e.cap [])
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live items) (helper : BuildWitness.NativeImage p live m old)
    (fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (present : r 10 ≠ 0) (cache : r 17 ≠ 0) (look : LookupInput p live old m r n rows row method)
    (tables : GivesTables p live respond old r m n)
    (outputs : GivesOutputs p live respond old r m n row method out)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt q t, ReturnedFetched p live respond old vm pair main alt r m e.script e.cap
      (word ver) (word program.length) n row method out q t := by
  have fits := Program.size found
  obtain ⟨vm, pair, main, alt, s, path, ready, args⟩ := reaches_program env e clean push plain found
    stack guard room runtime apart free image first second size support allocations minimal witness
    p2sh observed helper present src
  obtain ⟨_, _, objects, -, -⟩ := id path
  obtain ⟨clear, pairClear⟩ := apart vm pair _ objects
  obtain ⟨read, write, low⟩ := lookup_spans second env
  obtain ⟨q, u, table, before, t, call, ret, last, ok, held⟩ := ready.finishLookup args look
    (programModel_some second (by omega) _ _ _ _ _ _ _) cache env support src free clear pairClear
    fetch read write guard image.guard image.apart (by have := image.room; omega) stack even
    (tables _ _ _ _ _ path) fun q u via => outputs _ _ _ _ _ q u path via
  exact ⟨vm, pair, main, alt, q, t, s, u, before, path, table, call, ret, last, ok, held⟩

/-- The table is a fresh object for the caller of NewEngine too. -/
theorem ReturnedFetched.fresh {ver size : Word} {s : State}
    (ret : ReturnedFetched p live respond old vm pair main alt r m script cap ver size n row method
      out q s) : Allocated p live (lookup old) q (8 * n.toNat) := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, store, -⟩, -⟩ := ret
  exact ⟨⟨store.1.1, store.1.2.1, store.1.2.2.mono fun _ no mem =>
    no (.inl (.inl (.inl (.inl (.inl mem)))))⟩, store.2⟩

end BtcLean.Impl.ISA.RV64.NewEngine
