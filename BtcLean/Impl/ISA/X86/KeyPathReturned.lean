import BtcLean.Impl.ISA.X86.KeyPathCaller
import BtcLean.Impl.ISA.X86.KeyPathOpened
import BtcLean.Impl.ISA.X86.SignReturned

/-!
  # The engine that NewEngine returns for a key spend on x86-64

  Checked claims:
  * This engine holds the key spend: the program, the witness, the cached hashes
    and the table with the spent output.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Loop (taken)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (TapOpened withCell)
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap most : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}

/-- The returned engine holds the key spend. -/
theorem KeyCaller.given
    (h : KeyCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap most key sig at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (opened : TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap
      (taken vm pair (withCell r q I)) s.mem)
    (same : ∀ x, I x → taken vm pair (withCell r q I) x ∧ s.mem x = m x) :
    KeyGiven p vm ctx (r 0 + 2) wit key sig items wcap most (taken vm pair (withCell r q I))
      s.mem := by
  exact key_given (cap := r 1 + -2) opened.spend opened.input opened.names h.program opened.large
    h.shape h.present.2 h.length h.annex (h.args ret opened same
      fun x hit => .inl (.inr hit))

end BtcLean.Impl.ISA.X86.WitnessKeyPath
