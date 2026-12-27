import BtcLean.Impl.ISA.X86.EngineCaller
import BtcLean.Impl.ISA.X86.EngineLookedUp
import BtcLean.Impl.ISA.X86.EngineNestedCalled
import BtcLean.Impl.ISA.X86.EngineProgramCalled

/-!
  # Callers of btcd with and without a fetcher on x86-64

  A caller of NewEngine can pass a fetcher for spent outputs or nil. For a
  witness program the constructor then asks the fetcher for the output of the
  signed input. A block check passes a fetcher.

  Checked claims:
  * For every witness program, NewEngine returns an engine that holds the
    program, with or without a fetcher. The program is in the output script or
    in the redeem script of a P2SH output.
  * The memory of this engine is ready for Execute.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (scriptHash_plain)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Arrival)
open BtcLean.Script (SpendContext isPayToScriptHash pushEncoding witnessProgram?)

/-- The caller passes a fetcher, which answers with the output at `out`. The runtime can serve the
lookup of NewEngine. The input script is at `script`. -/
structure Fetcher (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs : Word) (hash : Bool) (script len cap n rows row itab obj method out : Word) :
    Prop where
  /-- What the lookup reads. -/
  look : LookupInput p live old m r n rows row itab obj method
  /-- The runtime allocates the table. -/
  tables : OffersTables p live respond old fs r f m n
  /-- The fetcher answers with the output at `out`. -/
  outputs : OffersOutputs p live respond old fs r f m n row obj method out
  /-- For every returned engine, the heap and the stack are ready for Execute. The entry of the
  signed input in the table is one more input of Execute. -/
  later : ∀ vm pair main alt g q s, LookedUp hash p live respond old fs vm pair main alt r f m
      script len cap g n row obj method out q s →
    Arrival p H a (r 14) (fun x => I x ∨ Hits (cell r q, 8) x) vm pair main alt s.mem ∧
      room ≤ H.room s.mem

/-- The caller passes nil or a fetcher. -/
def Fetching (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs : Word) (hash : Bool) (script len cap : Word) : Prop :=
  readLE m (old + 208#64) 8 = 0 ∨ ∃ n rows row itab obj method out,
    Fetcher p live I respond H a room m r f old fs hash script len cap n rows row itab obj method
      out

/-- NewEngine has returned a new engine and a nil error. It asked the fetcher for the spent
output if there is a fetcher and a witness program. -/
def Created (hash : Bool) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State) (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (script len cap : Word) (t : State) (g : Option ProgramWords) : Prop :=
  Built hash p live respond sp fs vm pair main alt r f m script len cap t g ∨
    ∃ w n row obj method out q, g = some w ∧ LookedUp hash p live respond sp fs vm pair main alt r
      f m script len cap w n row obj method out q t

/-- NewEngine has returned an engine with the program `g`, and the heap and the stack are ready
for Execute. The inputs `J` are at least `I`. -/
def Opened (hash : Bool) (p : Permissions) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (room : Nat)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (t : State) (g : ProgramWords) (J : Word → Prop) (o : Word × Word) :
    Prop :=
  Created hash p live respond sp fs vm pair main alt r f m script len cap t (some g) ∧
    BuiltWith hash p live sp fs vm pair main alt r m script len cap t (some g) o ∧
    Arrival p H a (r 14) J vm pair main alt t.mem ∧ (∀ x, I x → J x) ∧ room ≤ H.room t.mem

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word}
  {i count ver : Nat} {sig pk redeem program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {sc : Word}

/-- An engine after a lookup. -/
theorem LookedUp.opened {hash : Bool} {vm pair main alt q n rows row itab obj method out : Word}
    {script len cap : Word} {g : ProgramWords} {s : State}
    (ret : LookedUp hash p live respond old fs vm pair main alt r f m script len cap g n row obj
      method out q s)
    (F : Fetcher p live I respond H a room m r f old fs hash script len cap n rows row itab obj
      method out) :
    ∃ J o, Opened hash p live I respond H a room old fs vm pair main alt r f m script len cap s g
      J o := by
  obtain ⟨arrival, enough⟩ := F.later _ _ _ _ _ _ _ ret
  have ⟨_, _, _, _, _, _, _, _, _, _, built, _⟩ := ret
  exact ⟨_, _, .inr ⟨_, _, _, _, _, _, _, rfl, ret⟩, built, arrival, fun _ => .inl, enough⟩

/-- For every witness program in the output script, NewEngine returns an engine that is ready
for Execute. -/
theorem EngineCaller.opens_program
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineCaller p live I respond H a room m r f old fs ra (sig := []) (pk := pk) at_ flags
      ctx sc)
    (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0) (cache : r 10 ≠ 0)
    (fetch : Fetching p live I respond H a room m r f old fs false at_.script 0 at_.cap) :
    ∃ vm pair main alt s J o, Opened false p live I respond H a room old fs vm pair main alt r f m
      at_.script (word ([] : List UInt8).length) at_.cap s (nativeWords r ver program.length)
      J o := by
  rcases fetch with nil | ⟨n, rows, row, itab, obj, method, out, F⟩
  · obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns_program found active present ⟨cache, nil⟩
    obtain ⟨arrival, enough⟩ := h.later vm pair main alt s _ ((program_ordinary found).symm ▸
      (Bool.and_false _).symm ▸ ret)
    exact ⟨vm, pair, main, alt, s, I, _, .inl ret, ret.done, arrival, fun _ h => h, enough⟩
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := returns_fetched h.setup at_ observed clean push minimal
    (on.trans active) (p2sh.trans both) (program_ordinary found) found h.top h.zero.1 h.zero.2
    h.link.1 h.objects apart h.free h.parser h.unlocking h.locking h.size h.stack h.allocations
    code present cache F.look F.tables.gives F.outputs.gives h.source
  obtain ⟨J, o, done⟩ := ret.lookedUp.opened F
  exact ⟨vm, pair, main, alt, s, J, o, done⟩

/-- For every witness program in the redeem script of a P2SH output, NewEngine returns an engine
that is ready for Execute. -/
theorem EngineCaller.opens_nested
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineCaller p live I respond H a room m r f old fs ra (pk := pk) at_ flags ctx sc)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program))
    (wide : 7 ≤ redeem.length ∨ Execute.Blocks p) (active : flags.witness = true)
    (deep : RedeemStack p live respond m r f old fs) (more : PushCode p live m old)
    (answers : PushRuntime p live respond old fs r f m (at_.script + 1) redeem.length)
    (cache : r 10 ≠ 0)
    (fetch : Fetching p live I respond H a room m r f old fs true at_.script (word sig.length)
      at_.cap) :
    ∃ vm pair main alt s J o c, Opened true p live I respond H a room old fs vm pair main alt r f m
      at_.script (word sig.length) at_.cap s (nestedWords at_.script c ver program.length)
      J o := by
  obtain ⟨both, observed, code⟩ := h.witness active
  rcases fetch with nil | ⟨n, rows, row, itab, obj, method, out, F⟩
  · obtain ⟨vm, pair, main, alt, s, c, -, ret⟩ := h.returns_nested only lock found wide active deep
      more ⟨cache, nil⟩ answers
    have marked : (flags.p2sh && isPayToScriptHash pk) = true := by rw [both, lock]; rfl
    obtain ⟨arrival, enough⟩ := h.later vm pair main alt s _ (marked.symm ▸ ret)
    exact ⟨vm, pair, main, alt, s, I, _, c, .inl ret, ret.done, arrival, fun _ h => h, enough⟩
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨-, shape, tokens, pushes⟩ := nested_shape found
  have last : (FinalData.last sig).data = redeem := by
    rw [only, FinalData.last, tokens]
    rfl
  have length := congrArg List.length (only.trans shape)
  rw [List.length_cons] at length
  obtain ⟨vm, pair, main, alt, q, s, c, -, ret⟩ := returns_nested_fetched h.setup at_ observed
    clean push minimal (on.trans active) (p2sh.trans both) h.top h.zero.1 h.zero.2 h.objects
    h.engine h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock h.short.1
    (only ▸ pushes) (scriptHash_plain lock) (last.symm ▸ found)
    (by rw [last]; exact only.trans shape) (wide.imp_left (by omega)) h.stack h.allocations code
    more (last.symm ▸ answers) h.source h.link.1 cache F.look F.tables F.outputs
  obtain ⟨J, o, done⟩ := ret.opened F
  exact ⟨vm, pair, main, alt, s, J, o, c, done⟩

end BtcLean.Impl.ISA.X86.NewEngine
