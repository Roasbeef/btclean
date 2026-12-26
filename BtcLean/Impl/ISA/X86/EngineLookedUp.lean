import BtcLean.Impl.ISA.X86.EngineFetched
import BtcLean.Impl.ISA.X86.EngineNested

/-!
  # NewEngine with a fetcher for a program inside P2SH on x86-64

  The caller passes a cache of the transaction hashes and a fetcher for spent
  outputs. For a witness program inside P2SH the constructor first asks the
  runtime for the push of the redeem script. After this it asks for a table and
  for the spent output, as for a native program.

  Checked claims:
  * For the direct push of a redeem script with a witness program, the
    constructor makes these calls. It returns the engine with the P2SH mark, the
    program, the table and a nil error.
  * A return for a native program is a special case of this result.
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
  {f : Flags} {sig pk program : List UInt8} {ver i count items : Nat} {g : ProgramWords}

/-- NewEngine called the runtime for a table and the fetcher for the output of the signed
input. It returned the engine `vm` with the witness program `g`. The table is at `q`, and `out`
is the answer. With `hash` the engine has the P2SH mark. -/
def LookedUp (hash : Bool) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State) (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (script len cap : Word) (g : ProgramWords) (n row obj method out q : Word)
    (t : State) : Prop :=
  ∃ s w u before, ViaStacks p live respond sp fs vm pair main alt r f m s ∧
    Rest p respond s w ∧
    ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) fs n q w u ∧
    ViaFetch p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m
      (lookup sp) (r 14) fs method obj row out u before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    BuiltWith hash p live sp fs vm pair main alt r m script len cap t (some g) (q, n) ∧
    readLE t.mem (cell r q) 8 = out

/-- The runtime allocates the table of the lookup, also after the requests for a push. -/
def OffersTables (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n : Word) : Prop :=
  ∀ vm pair main alt s w, ViaStacks p live respond sp fs vm pair main alt r f m s →
    Rest p respond s w →
    GivesTable p (duringLookup live sp vm pair main alt) respond w (lookup sp) (r 14) fs n

/-- The fetcher returns the output `out`, also after these requests. -/
def OffersOutputs (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n row obj method out : Word) :
    Prop :=
  ∀ vm pair main alt s w q u, ViaStacks p live respond sp fs vm pair main alt r f m s →
    Rest p respond s w →
    ViaTable p (duringLookup live sp vm pair main alt) respond (lookup sp) (r 14) fs n q w u →
    GivesOutput p (withObject (duringLookup live sp vm pair main alt) q (8 * n.toNat)) respond m u
      (lookup sp) (r 14) fs method obj row out

/-- For a native program there are no requests between the stacks and the lookup. -/
theorem OffersTables.gives (h : OffersTables p live respond sp fs r f m n) :
    GivesTables p live respond sp fs r f m n :=
  fun _ _ _ _ _ via => h _ _ _ _ _ _ via (.inl rfl)

/-- The same for the fetcher. -/
theorem OffersOutputs.gives (h : OffersOutputs p live respond sp fs r f m n row obj method out) :
    GivesOutputs p live respond sp fs r f m n row obj method out :=
  fun _ _ _ _ _ _ _ via table => h _ _ _ _ _ _ _ _ via (.inl rfl) table

/-- The return for a native program. -/
theorem ReturnedFetched.lookedUp {t : State}
    (h : ReturnedFetched p live respond sp fs vm pair main alt r f m script cap g n row obj method
      out q t) :
    LookedUp false p live respond sp fs vm pair main alt r f m script 0 cap g n row obj method out
      q t := by
  obtain ⟨s, u, before, via, table, fetch, ret, last, ok, held⟩ := h
  exact ⟨s, s, u, before, via, .inl rfl, table, fetch, ret, last, ok, held⟩

/-- For a P2SH input whose input script is the direct push of a witness program, the
constructor asks for the spent output. It returns the engine that holds the P2SH mark, the
program and the answer. -/
theorem returns_nested_fetched (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live items)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (free : StackClearAt true live sp) (deep : RedeemStack p live respond m r f sp fs)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (lock : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (plain : Script.witnessProgram? pk = none)
    (found : Script.witnessProgram? (FinalData.last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (wide : 8 ≤ sig.length ∨ Execute.Blocks p) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp fs r f m) (code : WitnessCode p live m sp)
    (more : PushCode p live m sp)
    (answers : PushRuntime p live respond sp fs r f m (e.script + 1)
      (FinalData.last sig).data.length) (src : Transaction p live sp (r 7))
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) (cache : r 10 ≠ 0)
    (look : LookupInput p live sp m r n rows row itab obj method)
    (tables : OffersTables p live respond sp fs r f m n)
    (outputs : OffersOutputs p live respond sp fs r f m n row obj method out) :
    ∃ vm pair main alt q t c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      LookedUp true p live respond sp fs vm pair main alt r f m e.script (word sig.length) e.cap
        (nestedWords e.script c ver program.length) n row obj method out q t := by
  obtain ⟨vm, pair, main, alt, s, w, c, fits, ⟨engine', array', nonnull⟩, path, pushed, ready⟩ :=
    nested_ready env e observed clean push minimal on active stack lo hi runtime engine array free
      deep image scanner first second size lock bound valid plain found single wide support
      allocations code more answers src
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
      exact nonnull) cache env support src free engine' array' code.fetch
    (lookupAccess second.access.layout.read env.read)
    (lookupAccess second.access.layout.write env.write) second.access.guard image.guard image.apart
    room stack canonical (tables _ _ _ _ _ _ path (.inr pushed))
    fun q u via => outputs _ _ _ _ _ _ q u path (.inr pushed) via
  exact ⟨vm, pair, main, alt, q, t, c, fits, s, w, u, before, path, .inr pushed, table, call, ret,
    last, ok, held⟩

end BtcLean.Impl.ISA.X86.NewEngine
