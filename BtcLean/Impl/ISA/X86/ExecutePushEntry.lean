import BtcLean.Impl.ISA.X86.ExecutePushFirst
import BtcLean.Impl.ISA.X86.EngineParseComplete

/-!
  # A first x86-64 payload from NewEngine entry

  Both scripts are complete and the selected script starts with a
  bounded direct or prefixed push. With WITNESS disabled and the P2SH
  marker unset, the ordinary constructor supplies the empty stacks and
  tokenizer for Execute. The four typed constructor allocations are
  the only external calls. The result stops at the return to Step.

  Checked claims:
  * The constructor and Execute use the same selected script, pointer,
    capacity, engine and stack allocation.
  * The first direct or prefixed push returns the original data slice
    to Step in the first main stack slot.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {sig pk : List UInt8} {i total : Nat}

/-- From the linked constructor entry, four allocation responses
suffice to return an engine and push the first data slice of its
selected script. The checked path stops on return to Step, before
the stack limit and end-of-script checks. -/
theorem newEngineFirstPush (env : Setup p live old m)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i total sig.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (pushOnly : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false)
    (stack : r 4 = old + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond old fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      ClearAt true old vm 440 ∧ ClearAt true old pair 48)
    (free : StackClearAt true live old)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) e.script e.cap sig)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (outside : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script (word sig.length) e.cap s →
      DisjointRead main (24 * 1003) (child old) 440)
    (ra : Word) (selected : bytes = if sig = [] then pk else sig)
    (nonempty : 0 < bytes.length)
    (read : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    let data := if sig = [] then r 0 else e.script
    let capacity := if sig = [] then r 1 else e.cap
    Spend.Parses rest ∧ ∃ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script (word sig.length) e.cap s ∧
      CheckedArrives p (invoke s ra)
        (FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
          token rest s) := by
  have nil : word sig.length = 0 ↔ sig = [] := by
    constructor
    · intro eq
      have len := congrArg BitVec.toNat eq
      simp [word] at len
      exact List.length_eq_zero_iff.mp (by omega)
    rintro rfl
    rfl
  have active : word sig.length ≠ 0 ∨ r 3 ≠ 0 := by
    by_cases empty : sig = []
    · rw [ite_eq_left empty] at selected
      right
      intro eq
      have len := congrArg BitVec.toNat (size.symm.trans eq)
      simp [word] at len
      rw [selected] at nonempty
      omega
    exact .inl (mt nil.mp empty)
  have room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat := by
    have top : old + 136 = child old + 368 := by
      conv => lhs; lhs; rw [← child_top old]
      rw [BitVec.add_assoc]
      rfl
    rw [top]
    exact enough (region second.access.layout.write env.write) image.room (by decide)
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash env e active clean pushOnly skip stack lo hi second.access.guard room
      runtime apart free image first second size sigOk pkOk support allocations minimal witness
      src canonical
  let data := if sig = [] then r 0 else e.script
  let capacity := if sig = [] then r 1 else e.cap
  have ctx : ParseInput p live m old (r 14) data capacity bytes := by
    rw [selected]
    unfold data capacity
    split
    · exact second
    exact first
  have length : (if word sig.length = 0 then r 3 else word sig.length) = word bytes.length := by
    simp only [selected, size, nil]
    split <;> rfl
  have bound : bytes.length ≤ 10000 := by rw [selected]; split <;> assumption
  obtain ⟨tail, path⟩ :=
    firstPush ret env images image ctx code stack (fun a n live gap => (free a n live gap).clear)
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      (outside vm pair main alt s ret) (by simp only [nil, data]) length
      (by simp only [nil, capacity])
      nonempty bound ra read push limit
  exact ⟨tail, vm, pair, main, alt, s, ret, path⟩

end BtcLean.Impl.ISA.X86.Execute
