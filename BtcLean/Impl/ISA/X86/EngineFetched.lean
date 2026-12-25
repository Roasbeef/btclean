import BtcLean.Impl.ISA.X86.EngineLookupDone

/-!
  # NewEngine with a fetcher on btcd for x86-64

  The caller passes a cache of the transaction hashes and a fetcher for spent
  outputs. For a witness program the constructor asks the runtime for a table
  and the fetcher for the output of the signed input.

  Checked claims:
  * For a witness program the constructor makes both calls and returns the
    engine with a nil error. The answer is in the table of the engine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair main alt script cap n rows row itab obj method out q : Word}
  {f : Flags} {pk program : List UInt8} {ver i count items : Nat} {g : ProgramWords}

/-- The entry of the signed input in the table at `q`. -/
def cell (r : Nat → Word) (q : Word) : Word := q + r 6 <<< 3

/-- NewEngine called the runtime for a table and the fetcher for the output of
the signed input. It returned the engine `vm` with the witness program `g`. The
table is at `q`, and `out` is the answer. -/
def ReturnedFetched (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory) (script cap : Word)
    (g : ProgramWords) (n row obj method out q : Word) (t : State) : Prop :=
  ∃ s u before, ViaStacks p live respond sp fs vm pair main alt r f m s ∧
    ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) fs n q s u ∧
    ViaFetch p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m
      (lookup sp) (r 14) fs method obj row out u before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    SuccessWith (built false m vm pair script 0 cap r main alt (some g) (q, n))
      p live sp fs vm pair m r script 0 cap main alt t ∧ readLE t.mem (cell r q) 8 = out

/-- The runtime allocates the table of the lookup. -/
def GivesTables (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n : Word) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond sp fs vm pair main alt r f m s →
    GivesTable p (duringLookup live sp vm pair main alt) respond s (lookup sp) (r 14) fs n

/-- The fetcher returns the output `out`. -/
def GivesOutputs (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n row obj method out : Word) : Prop :=
  ∀ vm pair main alt s q u, ViaStacks p live respond sp fs vm pair main alt r f m s →
    ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) fs n q s u →
    GivesOutput p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m u
      (lookup sp) (r 14) fs method obj row out

/-- On a native witness program the constructor asks for the spent output and
returns the engine that holds the program and the answer. -/
theorem returns_fetched (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count ([] : List UInt8).length)
    (observed : e.WitnessFields live items)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ordinary : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap [])
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (present : r 0 ≠ 0) (cache : r 10 ≠ 0)
    (look : LookupInput p live sp m r n rows row itab obj method)
    (tables : GivesTables p live respond sp fs r f m n)
    (outputs : GivesOutputs p live respond sp fs r f m n row obj method out)
    (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt q t, ReturnedFetched p live respond sp fs vm pair main alt r f m e.script
      e.cap (nativeWords r ver program.length) n row obj method out q t := by
  have fits := Program.size found
  have span := (second.access.lookup 0 (by omega)).2.2.1
  obtain ⟨vm, pair, main, alt, s, engine, array, path, ready⟩ :=
    program_ready env e observed clean push minimal on hash ordinary found stack lo hi runtime apart
      free image first second size support allocations code present src
  have pointer : r 0 + 2 ≠ 0 := fun zero => by
    have high := span.1
    have zero := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at zero
    change ((r 0).toNat + 2) % 2 ^ 64 = 0 at zero
    omega
  have room : (readLE m (r 14 + 16) 8).toNat < sp.toNat := by
    have guard := image.room
    have low := second.access.layout.read.1
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    omega
  obtain ⟨q, u, table, before, t, call, ret, last, ok, held⟩ := ready.finishLookup look
    (by
      simp (disch := decide) only [helped, Option.elim_some, RV64.BuildWitness.stored,
        Scan.read_eight]
      exact pointer) cache env support src free engine array code.fetch
    (lookupAccess second.access.layout.read env.read)
    (lookupAccess second.access.layout.write env.write) second.access.guard image.guard image.apart
    room stack canonical (tables _ _ _ _ _ path) fun q u via => outputs _ _ _ _ _ q u path via
  exact ⟨vm, pair, main, alt, q, t, s, u, before, path, table, call, ret, last, ok, held⟩

end BtcLean.Impl.ISA.X86.NewEngine
