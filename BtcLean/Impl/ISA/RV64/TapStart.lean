import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.TapBase

/-!
  # NewEngine for a Taproot output on btcd for RV64

  Checked claims:
  * NewEngine returns an engine for a Taproot output, without a fetcher and
    with one that knows the spent output.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (Built)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- NewEngine returned the engine `vm` for the Taproot output with the locking
script at `r 10`. -/
def ReturnedKey (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond old vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Built p live old vm pair m r script cap main alt 1 (r 10 + 2) (word 32) (r 12 + -2) t

/-- NewEngine returned the engine `vm` for the Taproot output, with the answer
`out` of the fetcher in the table at `q`. -/
abbrev ReturnedWith (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap n row method out : Word)
    (q : Word) (t : State) : Prop :=
  ReturnedFetched p live respond old vm pair main alt r m script cap 1 (word 32) n row method out
    q t

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth i n c : Nat} {old ra wit rows row method out : Word}
  {table : Word} {key : List UInt8} {flags : Script.Flags}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i c 0}

/-- The locking script is a witness program, and the flags of the constructor
fit its checks. -/
private theorem plan
    (h : TapBase p live I respond H depth n m r old ra wit at_ flags key) :
    (((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0) ∧
    Script.isPayToScriptHash (0x51 :: 0x20 :: key) = false ∧
    Script.witnessProgram? (0x51 :: 0x20 :: key) = some (1, key) := by
  refine ⟨?_, by simp [Script.isPayToScriptHash], by simp [Script.witnessProgram?, h.size]⟩
  have rules := h.rules
  rw [h.mask]
  generalize flags = f at rules
  cases f
  decide +revert +kernel

/-- NewEngine returns an engine without a table of spent outputs. -/
theorem TapBase.start
    (h : TapBase p live I respond H depth n m r old ra wit at_ flags key) (fetcher : r 9 = 0) :
    ∃ vm pair main alt s,
      ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s := by
  obtain ⟨⟨clean, push, active, minimal, segwit⟩, plain, found⟩ := plan h
  obtain ⟨vm, pair, main, alt, before, t, path, last, step, ok⟩ := returns_program h.setup at_ clean
    push plain found h.top h.guard.1 h.guard.2 h.objects h.apart h.free h.parser h.unlockAt h.lockAt
    h.length.2 h.stack h.allocations minimal segwit active h.observed h.builder h.lookup h.length.1
    h.cache fetcher h.source h.even.1
  rw [h.size] at ok
  exact ⟨vm, pair, main, alt, t, before, path, last, step, ok⟩

/-- NewEngine returns an engine with the spent output. -/
theorem TapBase.startWith
    (h : TapBase p live I respond H depth n m r old ra wit at_ flags key)
    (look : LookupInput p live old m r table rows row method)
    (tables : GivesTables p live respond old r m table)
    (outputs : GivesOutputs p live respond old r m table row method out) :
    ∃ vm pair main alt q s, ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap
      table row method out q s := by
  obtain ⟨⟨clean, push, active, minimal, segwit⟩, plain, found⟩ := plan h
  have ret := returns_fetched h.setup at_ clean push plain found h.top h.guard.1 h.guard.2 h.objects
    h.apart h.free h.parser h.unlockAt h.lockAt h.length.2 h.stack h.allocations minimal segwit
    active h.observed h.builder h.lookup h.length.1 h.cache look tables outputs h.source
    h.even.1
  rwa [h.size] at ret

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
