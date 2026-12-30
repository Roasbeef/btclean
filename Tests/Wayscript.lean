import BtcLean.Script.Pq.Wayscript
import Tests.WayscriptVectors
import Tests.Taproot

/-!
  # Wayscript spends and opcode boundaries

  Independent Go signers cover every key type and all six hash types.
  The current and other input each carry an annex. The other input spends
  a 0xc0 leaf, which contributes to the digest without executing.
-/

namespace Tests.Wayscript

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq.Wayscript
open Tests.Taproot (hex)

set_option linter.hashCommand false

private def input (id : UInt8) (vout seqNo : UInt32) (items : List (List UInt8)) :
    Option SegwitInput := do
  let witness ← CountedList.ofList? (← items.mapM CountedList.ofList?)
  let prev : OutPoint := ⟨⟨List.replicate 32 id, by simp⟩, vout⟩
  return ⟨⟨prev, Sighash.emptyScript, seqNo⟩, witness⟩

private def proof : Pq.MerkleProof := ⟨0xc2, [List.replicate 32 0xaa]⟩

private def script (key : List UInt8) : List UInt8 :=
  [0, 0x63, 0x51, 0x68, 0xab] ++ pushEncoding key ++ [0xac]

private def spend (code : List UInt8) (args : List (List UInt8))
    (control : Pq.MerkleProof := proof) (annex : List (List UInt8) := [[0x50]])
    (other : List (List UInt8) := [[0x50, 0x22]]) (version : UInt8 := 0x52) :
    Option SpendContext := do
  let first ← input 1 7 11 (args ++ [code, control.encode] ++ annex)
  let second ← input 2 8 12 ([[], [0xc0]] ++ other)
  let ins : CountedList SegwitInput := ⟨[first, second], by simp⟩
  let outs : CountedList TxOut := ⟨[⟨777, ⟨⟨[0x51], by simp⟩⟩⟩], by simp⟩
  let a ← Tests.Taproot.scriptOfBytes? ([0x52, 32] ++ control.root code)
  let b ← Tests.Taproot.scriptOfBytes? ([version, 32] ++ Script.Taproot.tapLeafHash 0xc0 [])
  if h : ∃ i, i ∈ ins.val ∧ i.witness.NonEmpty then
    return ⟨[⟨10000, a⟩, ⟨20000, b⟩], 0, .segwit 2 ins outs 42 h⟩
  else failure

private def accepts (ctx : SpendContext) : Bool :=
  match verifyInput ctx with
  | .ok () => true
  | .error _ => false

private def checkVector (v : String × String × String) : Bool := Id.run do
  let key := hex v.1
  let sig := hex v.2.2
  let some ht := sig.getLast? | return false
  let code := script key
  let path := leafPathHash code proof
  let some ctx := spend code [sig] | return false
  unless message ctx path key ht 4 == some (hex v.2.1) do return false
  unless accepts ctx && accepts { ctx with index := 1 } do return false
  let some bad := spend code [sig.set 1 (sig[1]! ^^^ 1)] | return false
  if accepts bad then return false
  let some changed := spend code [sig] (other := [[0x50, 0x23]]) | return false
  unless accepts changed == Sighash.Taproot.anyoneCanPay ht do return false
  let some removed := spend code [sig] (other := []) | return false
  unless accepts removed == Sighash.Taproot.anyoneCanPay ht do return false
  let some missing := spend code [sig] (annex := []) | return false
  if accepts missing then return false
  let some short := spend code [sig.dropLast] | return false
  return !accepts short

#guard vectors.length == 8
#guard vectors.all checkVector

private def pathChecks : Bool := Id.run do
  let key := hex vectors[0]!.1
  let code := script key
  let leaf := Script.Taproot.tapLeafHash 0xc2 code
  let shallow : Pq.MerkleProof := ⟨0xc2, [proof.root code]⟩
  let deep : Pq.MerkleProof := ⟨0xc2, proof.path ++ [leaf]⟩
  unless shallow.root code == deep.root code do return false
  let some a := spend code [hex shallowPath] shallow | return false
  let some b := spend code [hex shallowPath] deep | return false
  let some old := spend code [hex oldMessage] | return false
  return accepts a && !accepts b && !accepts old

#guard pathChecks

private def hybridChecks : Bool := Id.run do
  let left := hex vectors[2]!.1
  let right := hex otherKey
  let l := hex sharedLeft
  let r := hex sharedRight
  let code := pushEncoding left ++ [0xad] ++ pushEncoding right ++ [0xac]
  let some good := spend code [r, l] | return false
  let some wrong := spend code [r, r] | return false
  let swapped := (l.drop 64).take 131 ++ l.take 64 ++ [1]
  let some reordered := spend code [r, swapped] | return false
  let wrongKey := [3] ++ left.drop 33 ++ (left.drop 1).take 32
  let some bad := spend (script wrongKey) [hex vectors[2]!.2.2] | return false
  return left.take 33 == right.take 33 && left != right && accepts good &&
    !accepts wrong && !accepts reordered && !accepts bad

#guard hybridChecks

private def annexChecks : Bool := Id.run do
  let some ctx := spend [0x51] [] | return false
  let path := leafPathHash [0x51] proof
  let last := { ctx with index := 1 }
  unless (message last path [1] 1 4).isSome do return false
  for ht in [0, 3, 0x80, 0x83, 0xff] do
    if (message last path [1] ht 4).isSome then return false
  for program in [[0x51, 2, 0x4e, 0x73], [0x51, 32] ++ path, [0x53, 32] ++ path] do
    let some out := Tests.Taproot.scriptOfBytes? program | return false
    let some changed := spend [0x51] [] (other := []) | return false
    let outputs := ctx.spentOutputs.set 1 ⟨20000, out⟩
    let a := message { ctx with spentOutputs := outputs } path [1] 1 4
    let b := message { changed with spentOutputs := outputs } path [1] 1 4
    unless a.isSome && a == b do return false
  return true

#guard annexChecks

private def eval (code : List UInt8) (stack : List (List UInt8)) : Bool :=
  match execute .rejectAll 0 code stack with
  | .ok () => true
  | .error _ => false

private def checkLimit (code : List UInt8) (stack : List (List UInt8)) (err : ScriptError) :
    Bool :=
  match execute .rejectAll 0 code stack with
  | .error (.script e) => e == err
  | _ => false

private def debit (code : List UInt8) (stack : List (List UInt8)) (price : Nat) : Bool :=
  let checker := { SignatureChecker.rejectAll with checkSchnorr := fun _ _ _ => .ok () }
  match execute checker price code stack, execute checker (price - 1) code stack with
  | .ok (), .error (.script .tapscriptValidationWeight) => true
  | _, _ => false

#guard debit [0xac] [[2], [1]] 131
#guard debit [0xad, 0x51] [[2], [1]] 131
#guard debit [0xba] [[2], [], [1]] 131
#guard debit [0xad, 0xac] [[2], [1], [1], [1]] 181

private def large : List UInt8 := List.replicate 521 1

#guard eval [0x75, 0x51] [List.replicate 6000 1]
#guard !eval [0x75, 0x51] [List.replicate 6001 1]
#guard eval [0x50, 0x4c] [List.replicate 6001 1]
#guard !eval [0x4d, 1, 1, 0x50] []
#guard !eval ([0, 0x63, 0x4d, 9, 2] ++ large ++ [0x68, 0x51]) []
#guard eval [0, 0x63, 0x76, 0x68] [large]
#guard eval [0x82, 0x77] [large]
#guard eval [0x6b, 0x6c] [large]
#guard eval [0x51, 0x7a, 0x77] [[1], large]
#guard !eval [0x51, 0x79, 0x6d] [[1], large]
#guard !eval [0x76, 0x75] [large]
#guard !eval [0x73, 0x75, 0x51] [List.replicate 521 0]
#guard !eval [0xa8] [large]
#guard !eval [0x87] [large, large]
#guard !eval [0x69, 0x51] [large]
#guard eval [0x75] (List.replicate 2 [1])
#guard checkLimit [0x6b, 0x51, 0x4f] (List.replicate 1000 [1]) .stackSize
#guard checkLimit [0x75] (List.replicate 1001 []) .stackSize
#guard checkLimit [0x7d] [large, []] .pushSize
#guard checkLimit [0x78] [[], large] .pushSize
#guard checkLimit [0x70] [[], [], [], large] .pushSize
#guard checkLimit [0x6f] [[], [], large] .pushSize
#guard eval [0x50] (List.replicate 1001 [])

private def openingChecks : Bool := Id.run do
  let some ctx := spend [0x51] [] | return false
  let some unknown := spend [0x6a] [] ⟨0xc3, []⟩ | return false
  let some badLength := spend [0x51] [] ⟨0xc2, [[1]]⟩ | return false
  let some tooDeep := spend [0x51] [] ⟨0xc2, List.replicate 129 (List.replicate 32 0)⟩
    | return false
  let some atLimit := spend [0x51] [] ⟨0xc2, List.replicate 128 (List.replicate 32 0)⟩
    | return false
  return accepts ctx && accepts unknown && accepts atLimit && !accepts tooDeep &&
    !accepts badLength && !accepts { unknown with spentOutputs := ctx.spentOutputs } &&
    !accepts { ctx with index := 2 } && !accepts { ctx with spentOutputs := [] }

#guard openingChecks

private def wire (code : List UInt8) (args : List (List UInt8))
    (version : UInt8 := 0xc2) : Bool :=
  (spend code args ⟨version, []⟩).any accepts

#guard [0, 4, 5, 0x80, 0xff].all fun t => wire [0xac] [[1], [t]]
#guard wire [0xad, 0x51] [[1], [4]]
#guard wire [0xba] [[1], [], [4]]
#guard wire [0xba] [[], [1], [1]]
#guard !wire [0xba] [[1], [1, 2, 3, 4, 5], [4]]
#guard !wire [0xad, 0x51] [[], [4]]
#guard wire [0xac, 0x91] [[], [1]]
#guard !wire [0xac, 0x91] [[], []]
#guard wire [0x6a] [] 0xc3
#guard !wire [0x6a] []
#guard !wire [0xac] [[1], [1]]

end Tests.Wayscript
