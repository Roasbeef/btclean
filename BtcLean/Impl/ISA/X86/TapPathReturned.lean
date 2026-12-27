import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.EngineProgramCalled
import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.TapPathCaller
import BtcLean.Impl.ISA.X86.TapPathOpened

/-!
  # The engine that NewEngine returns for a Taproot output on x86-64

  Checked claims:
  * NewEngine asks the fetcher for the output of the signed input, and it
    returns an engine and a nil error.
  * This engine names the program and the witness, and its fields up to the
    hash cache are inputs of Execute.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (versionOneScript witnessProgram_versionOne)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Covers SpendGiven)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {K : Word → Prop}

/-- The state after a return with a lookup. The table is a new object, and the entry of the
signed input holds the answer of the fetcher. -/
theorem fetched_done {script cap : Word} {g : ProgramWords}
    (h : ReturnedFetched p live respond old fs vm pair main alt r f m script cap g n row obj method
      out q s) :
    BuiltWith false p live old fs vm pair main alt r m script 0 cap s (some g) (q, n) ∧
      readLE s.mem (cell r q) 8 = out ∧ Span p.readable q (8 * n.toNat) ∧ q.toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, made, -⟩, -, -, -, ok, held⟩ := h
  exact ⟨ok, held, made.1.2.1.mono fun _ user => user.2, made.2.2.1⟩

/-- NewEngine returns an engine that holds the program and the spent output. -/
theorem TapCaller.returns
    (h : TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap key at_ flags ctx) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
      at_.cap (nativeWords r 1 key.length) n row obj method out q s := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness h.active.1
  have found := witnessProgram_versionOne h.program
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  exact returns_fetched h.setup at_ observed clean push minimal (on.trans h.active.1)
    (p2sh.trans both) (program_ordinary found) found h.top h.zero.1 h.zero.2 h.link.1 h.objects
    apart h.free h.parser h.unlocking h.locking h.size h.stack h.allocations code h.present.1
    h.hashes h.look h.tables h.outputs h.source

/-- The entry of the signed input, with a scaled index. -/
theorem cell_eq (index : r 6 = word i) : cell r q = q + word (8 * i) := by
  rw [cell, index]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Every returned engine for a Taproot output holds the spend. -/
theorem tap_opened {J : Word → Prop} {x : Word} {o : Word × Word}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ctx) (size : key.length = 32)
    (slice : RV64.NewEngine.SliceAt m (Spend.TxRead.entry m (r 7 + 8) ctx.index + 64) wit
      (word items.length) (word wcap)) (held : Witnessed p I m wit items)
    (small : items.length < 2 ^ 29)
    (ret : Rested false I vm pair main alt r x m at_.script (word ([] : List UInt8).length) at_.cap
      s (some (nativeWords r 1 key.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (cover : Covers vm pair I K) :
    TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap K s.mem := by
  obtain ⟨⟨text, read⟩, some'⟩ := h.native_text (witnessProgram_versionOne size)
  refine ⟨h.spending_in ret arrival cover,
    h.witness_held_in slice held small ret arrival cover text read some', ret.words, size, ?_, ?_,
    ?_⟩
  · have fits := h.locking.fits
    rw [key_length size] at fits
    have : (r 1 + -2).toNat = (r 1).toNat - 2 := by
      bv_omega
    omega
  · have field := arrival.engine.read.field 0 128 (by decide)
    rw [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero vm] at field
    exact ⟨field.1, fun j lt => cover.first _ (hits_offset lt)⟩
  · rw [ret.arguments.1, h.mask]
    rfl

/-- The returned engine holds the spend. -/
theorem TapCaller.opened
    (h : TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap key at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (arrival : Loop.Arrival p H a (r 14) (withCell r q I) vm pair main alt s.mem)
    (cover : Covers vm pair I K) :
    TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap K s.mem :=
  tap_opened h.toEngineBase h.program (h.body.2 ▸ h.slice) h.held h.small
    (h.rested (fetched_done ret).1) arrival cover

end BtcLean.Impl.ISA.X86.WitnessTap
