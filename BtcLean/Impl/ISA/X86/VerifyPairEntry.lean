import BtcLean.Impl.ISA.X86.VerifyPairMapped
import BtcLean.Impl.ISA.X86.VerifyPushEntry

/-!
  # Assumptions at the x86-64 locking call for two data pushes

  The interpreter starts with an empty stack. The second push grows
  its stack array and may also grow its separate reader allocation.

  Checked claims:
  * Both payloads together fit the script limit.
  * The array and both payloads are separate allocations outside
    the caller's protected memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

variable {err dest array address cursor : Word} {payload rest : List UInt8}
  {item : Script.Token} {next : UInt8}

/-- Two complete pushes of legal payload lengths fit the base
script limit even with four-byte length fields on both tokens. -/
theorem pairLength (parse : Script.Token.read op tail = some (token, next :: rest))
    (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (limit : item.data.length ≤ 520) : (op :: tail).length ≤ 10000 := by
  have size {tok : Script.Token} (h : tok.data.length ≤ 520) : tok.byteSize ≤ 525 := by
    rw [Script.Token.byteSize, Script.Token.lengthFieldSize]
    split_ifs <;> omega
  rw [← (Script.Token.read_consumes parse).2.2.2,
    ← (Script.Token.read_consumes readNext).2.2.2, List.length_nil]
  have first := size bound
  have second := size limit
  omega

open Eval.Payload (ReachedPair pairAllocations freshPrior)

/-- The first payload, new array and second payload are disjoint
allocations outside the caller's protected bytes. -/
theorem ownedPair {k : Nat}
    (run : ReachedPair p live response bias move sp low fs cursor stop ptr dest array address
      n k rest s t) (pos : 0 < n) (positive : 0 < k) :
    PairOwned p live array ptr address n k := by
  obtain ⟨_, _, _, _, _, _, _, _, first, _, larger, last⟩ := run
  obtain ⟨slots, top⟩ := pairAllocations larger last
  exact ⟨pos, positive, first, freshPrior slots fun _ h => .inl h,
    freshPrior top fun _ h => h.imp_left .inl⟩

/-- The interpreter asks for the allocations and releases reached
from the actual locking call. The larger stack insertion requires
a resolved bulk copy only for a payload longer than one byte. -/
def PairHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err canary data stop : Word) (len : Nat) (token item : Script.Token)
    (rest : List UInt8) (s : State) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  let cursor := data + word token.byteSize
  let n := token.data.length
  let k := item.data.length
  let cap := max n k
  Eval.Payload.Runtime p live response base sp low s ∧
  Eval.Payload.Allocations p live response base sp low n s ∧
  Eval.Payload.Replacement p live response base move sp low fs cursor stop n rest s ∧
  (∀ buf fresh ptr dest t u,
    Eval.Payload.ReachedAppend p live response base move sp low fs cursor stop buf fresh ptr
      dest n k rest s t →
    CheckedTrace p t u →
    Eval.Payload.AppendCall base sp low fs (s.regs 7) (s.regs 6) (fresh + 24) t.mem u →
    Eval.Payload.AtAppend p live base sp low fs err canary
      (bias + coreAMD64VerifyScriptBase + 523) data stop cursor dest fresh ptr len cap
      s.regs token.data item s.mem u →
    StackCopy.GrowthRuntime p (Eval.Payload.appending live fresh ptr dest n cap)
      response bias move (low + 16) 1 k u) ∧
  Eval.Payload.Retire p live response bias move sp low fs err canary
    (bias + coreAMD64VerifyScriptBase + 523) data stop s.regs s.flags s.mem len token rest item ∧
  Eval.Payload.PairCleanup p live response bias move sp low fs cursor stop n k rest s

end BtcLean.Impl.ISA.X86.Verify
