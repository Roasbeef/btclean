import BtcLean.Impl.ISA.Spend.KeyHashHandlers
import BtcLean.Impl.ISA.Spend.KeyHashResults
import BtcLean.Impl.ISA.Spend.KeyHashStacks
import BtcLean.Impl.ISA.Spend.KeyHashComparisons
import BtcLean.Impl.ISA.Spend.KeyHashRejections
import BtcLean.Impl.ISA.Spend.KeyHashSignatures
import BtcLean.Impl.ISA.Spend.KeyHashBadShape
import BtcLean.Impl.ISA.Spend.SplitBoundary
import BtcLean.Impl.ISA.Spend.PushExample

/-!
  # Four P2PKH prefixes on the last of three inputs

  The hash contains bytes that would be opcodes outside a push.
  The example payloads are arbitrary bytes. No signature validity
  is needed before the first locking opcode.

  Checked claims:
  * A direct push followed by PUSHDATA1 reaches all four prefixes.
  * Two maximum size PUSHDATA4 pushes occupy 1,050 bytes and
    reach the same four points.
  * Both examples reach all four linked OP_HASH160 handlers,
    the two btcd Sum replies and both Core constructor calls.
  * A matching commitment and the two maximum pushes reach
    the four operand readbacks.
  * Changing the first commitment byte changes both btcd results
    from a one-byte true to an empty false. The two Core bits change too.
  * All four comparisons also agree at the maximum two-push length.
  * Changing the commitment makes all four callers reject both examples.
  * A matching but malformed key reaches all four signature sites.
  * Both examples and two keys with swapped length tags yield false
    for the selected input and all four public returns.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashBoundary

open SplitBoundary (input tx coin coins)
open KeyHashFixture (Prefixes reach_four Handlers handlers_four HashCalls hashCalls_four)
open KeyHashFixture (HashPairs hashPairs_four HashStacks hashStacks_four)

open KeyHashFixture (Comparisons comparisons_four Rejections reject_four)

set_option maxRecDepth 65536

private def hash : List UInt8 := List.replicate 20 0xac

private theorem check {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    Prefixes 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact reach_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- Two different push encodings on the last input put the byte
one above zero at the start of the P2PKH program. -/
theorem mixed :
    Prefixes 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  check PushExample.seq

private def data (x : UInt8) : List UInt8 := List.replicate 520 x

private def push (x : UInt8) : List UInt8 := [78, 8, 2, 0, 0] ++ data x

private theorem maximumSequence :
    PushSequence (push 76 ++ push 255) [⟨78, data 76⟩, ⟨78, data 255⟩] := by
  refine PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 76 ++ push 255)
    (token := ⟨78, data 76⟩) (rest := push 255) (by decide +kernel) (by simp [data])
    (by simp [data]) ?_
  exact PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 255)
    (token := ⟨78, data 255⟩) (rest := []) (by decide +kernel) (by simp [data])
    (by simp [data]) .nil

/-- The largest pair of legal pushes fills 1,050 bytes and reaches
the same linked positions on the last input of three. -/
theorem maximum :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    sig.length = 1050 ∧
      Prefixes 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ := by
  exact ⟨by decide +kernel, check maximumSequence⟩

private theorem handlers {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    Handlers 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact handlers_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- A direct push and a PUSHDATA1 on input two of three reach
all four hash handlers with the byte one duplicated. -/
theorem mixed_handlers :
    Handlers 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  handlers PushExample.seq

/-- Both maximum PUSHDATA4 pushes reach the four hash handlers
with all 520 bytes of the second push duplicated. -/
theorem maximum_handlers :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    Handlers 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ :=
  handlers maximumSequence

private theorem calls {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    HashCalls 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact hashCalls_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- A direct push and a PUSHDATA1 on input two of three reach
the four hash calls with the byte one as the key. -/
theorem mixed_calls :
    HashCalls 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  calls PushExample.seq

/-- The two maximum pushes supply the complete 520-byte key to
the four callers, including both modeled Go digest results. -/
theorem maximum_calls :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    HashCalls 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ :=
  calls maximumSequence

private theorem pairs {sig h : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashPairs 2 3 sig h signature key := by
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact hashPairs_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- The four machines recover matching operands when the locking
hash commits to the mixed script's one-byte public-key payload. -/
theorem matching_pairs :
    HashPairs 2 3 PushExample.bytes (Hash160.hash160 [1]) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  pairs PushExample.seq (Hash160.hash160_length _)

/-- Two 520-byte PUSHDATA4 items yield the same four readbacks
with a commitment consisting entirely of CHECKSIG bytes. -/
theorem maximum_pairs :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    HashPairs 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ :=
  pairs maximumSequence (by decide)

private theorem results {sig h : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashStacks 2 3 sig h signature key
      (Script.Interpreter.encodeBool (decide (Hash160.hash160 key.data = h))) := by
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact hashStacks_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- Matching the selected key's hash puts the byte one on both
btcd stacks. Core retains that digest and the matching commitment. -/
theorem matching_stacks :
    HashStacks 2 3 PushExample.bytes (Hash160.hash160 [1]) ⟨1, [0]⟩ ⟨76, [1]⟩ [1] := by
  have hit := results PushExample.seq (Hash160.hash160_length [1])
  rw [decide_eq_true (show Hash160.hash160 [1] = Hash160.hash160 [1] from rfl)] at hit
  exact hit

/-- Change the first byte of a nonempty commitment and keep its tail. -/
def changeFirst : List UInt8 → List UInt8
  | [] => []
  | b :: rest => (if b = 0 then 1 else 0) :: rest

/-- Changing the first byte gives a distinct twenty-byte commitment. -/
theorem changeFirst_ne {h : List UInt8} (size : h.length = 20) :
    (changeFirst h).length = 20 ∧ h ≠ changeFirst h := by
  cases h with
  | nil => simp at size
  | cons b rest =>
    refine ⟨size, ?_⟩
    by_cases bit : b = 0 <;> simp [changeFirst, bit]

/-- Changing just the first byte of the same commitment leaves
empty slices on both btcd stacks. Both Core callers still have
the unmodified digest and the different commitment. -/
theorem mismatching_stacks :
    HashStacks 2 3 PushExample.bytes (changeFirst (Hash160.hash160 [1])) ⟨1, [0]⟩ ⟨76, [1]⟩ [] := by
  obtain ⟨size, ne⟩ := changeFirst_ne (Hash160.hash160_length [1])
  have miss := results PushExample.seq size
  rw [decide_eq_false ne] at miss
  exact miss

private theorem comparisons {sig h : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) (size : h.length = 20) :
    Comparisons 2 3 sig h signature key (decide (Hash160.hash160 key.data = h)) := by
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact comparisons_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- Committing to the actual key bytes sets both btcd slices
and both Core registers to their true encoding. -/
theorem matching_comparisons :
    Comparisons 2 3 PushExample.bytes (Hash160.hash160 [1]) ⟨1, [0]⟩ ⟨76, [1]⟩ true := by
  have hit := comparisons PushExample.seq (Hash160.hash160_length [1])
  rw [decide_eq_true (show Hash160.hash160 [1] = Hash160.hash160 [1] from rfl)] at hit
  exact hit

/-- Changing only the first byte of the commitment changes all
four linked comparisons to false on the same selected input. -/
theorem mismatching_comparisons :
    Comparisons 2 3 PushExample.bytes (changeFirst (Hash160.hash160 [1])) ⟨1, [0]⟩
      ⟨76, [1]⟩ false := by
  obtain ⟨size, ne⟩ := changeFirst_ne (Hash160.hash160_length [1])
  have miss := comparisons PushExample.seq size
  rw [decide_eq_false ne] at miss
  exact miss

/-- The four comparisons also agree on a matching commitment
after the largest pair of nonempty PUSHDATA4 pushes. -/
theorem maximum_comparisons :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    Comparisons 2 3 sig (Hash160.hash160 b) ⟨78, a⟩ ⟨78, b⟩ true := by
  have hit := comparisons maximumSequence (Hash160.hash160_length (data 255))
  rw [decide_eq_true (show Hash160.hash160 (data 255) = Hash160.hash160 (data 255) from rfl)]
    at hit
  exact hit

private theorem rejections {sig a b : List UInt8} {x y : UInt8}
    (seq : PushSequence sig [⟨x, a⟩, ⟨y, b⟩]) :
    Rejections 2 3 sig (changeFirst (Hash160.hash160 b)) ⟨x, a⟩ ⟨y, b⟩ false := by
  obtain ⟨size, different⟩ := changeFirst_ne (Hash160.hash160_length b)
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨check, rejected⟩ := reject_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size different
  rw [check] at rejected
  exact rejected

/-- A single changed commitment byte makes both clients on both
architectures return false for the mixed pushes on input two. -/
theorem mixed_rejections :
    Rejections 2 3 PushExample.bytes (changeFirst (Hash160.hash160 [1])) ⟨1, [0]⟩
      ⟨76, [1]⟩ false :=
  rejections (a := [0]) (b := [1]) (x := 1) (y := 76) PushExample.seq

/-- The same mismatch rejects on all four targets when each
unlocking push supplies the full 520 bytes via PUSHDATA4. -/
theorem maximum_rejections :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    Rejections 2 3 sig (changeFirst (Hash160.hash160 b)) ⟨78, a⟩ ⟨78, b⟩ false :=
  rejections (a := data 76) (b := data 255) (x := 78) (y := 78) maximumSequence

open KeyHashFixture (SignatureSites signatures_four_invalid)
open BtcLean.Secp256k1

private theorem layout {sig : List UInt8} (small : sig.length ≤ 10000) :
    TxLimits (tx sig small).body := by
  refine ⟨show 3 ≤ 2 ^ 15 by decide, show 1 ≤ 2 ^ 17 by decide, ?_,
    show 1 ≤ 2 ^ 20 by decide⟩
  change 1 + (1 + (sig.length + 0)) ≤ 2 ^ 20
  omega

private theorem malformed {sig a b : List UInt8} {x y : UInt8}
    (seq : PushSequence sig [⟨x, a⟩, ⟨y, b⟩])
    (small : sig.length ≤ 10000) (bad : b.length ≠ 33 ∧ b.length ≠ 65) :
    SignatureSites (tx sig small) 2 (input sig small) (Hash160.hash160 b) ⟨x, a⟩ ⟨y, b⟩ := by
  have size := Hash160.hash160_length b
  have fits := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have none : parseSec1 b = none := by
    cases h : parseSec1 b with
    | none => rfl
    | some p => have := Script.parseSec1_length h; omega
  exact (signatures_four_invalid (tx := tx _ small) (coins := coins _ fits) (i := 2)
    (input := input _ small) (coin := coin _ fits) (layout small) rfl rfl rfl seq rfl size rfl
    (Or.inl none)).2

/-- A matched one-byte key passes the comparison and reaches all
four signature sites on the final input despite its invalid length. -/
theorem mixed_signatures :
    let sig := PushExample.bytes
    SignatureSites (tx sig (by decide)) 2 (input sig (by decide))
      (Hash160.hash160 [1]) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  malformed (a := [0]) (b := [1]) (x := 1) (y := 76) PushExample.seq (by decide) (by decide)

/-- A 520-byte matching key and 520-byte signature reach all four
signature sites with PUSHDATA4 length fields. -/
theorem maximum_signatures :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    SignatureSites (tx sig (by decide +kernel)) 2 (input sig (by decide +kernel))
      (Hash160.hash160 b) ⟨78, a⟩ ⟨78, b⟩ :=
  malformed (a := data 76) (b := data 255) (x := 78) (y := 78) maximumSequence
    (by decide +kernel) (by simp [data])

open KeyHashFixture (BadShapeRejections reject_bad_shape_four)

/-- On the third input the reference check and all four public
returns reject despite a matching public-key hash. -/
def MalformedReturns (sig : List UInt8) (signature key : Script.Token) : Prop :=
  let h := Hash160.hash160 key.data
  ∃ (small : sig.length ≤ 10000) (fits : (Script.payToPubKeyHashScript h).length ≤ 10000),
    Script.scriptCheck .none (coins _ fits) 2 (tx sig small) = false ∧
      BadShapeRejections (tx sig small) 2 (input sig small) h signature key false

private theorem rejected {sig : List UInt8} {a b : Script.Token}
    (seq : PushSequence sig [a, b]) (bad : ¬ HasKeyShape b.data) :
    MalformedReturns sig a b := by
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have size := Hash160.hash160_length b.data
  have fits := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨verdict, runs⟩ := reject_bad_shape_four (tx := tx _ small) (coins := coins _ fits)
    (i := 2) (input := input _ small) (coin := coin _ fits) (layout small)
    rfl rfl rfl seq rfl size rfl bad
  rw [verdict] at runs
  exact ⟨small, fits, verdict, runs⟩

/-- All four callers reject a matching one-byte key on the last input. -/
theorem mixed_bad_shape :
    MalformedReturns PushExample.bytes ⟨1, [0]⟩ ⟨76, [1]⟩ := by
  apply rejected PushExample.seq
  change ¬ HasKeyShape [1]
  rw [HasKeyShape]
  decide

/-- All four callers reject a matching 520-byte key after two
maximum PUSHDATA4 pushes. -/
theorem maximum_bad_shape :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    MalformedReturns sig ⟨78, a⟩ ⟨78, b⟩ := by
  apply rejected maximumSequence
  change ¬ HasKeyShape (255 :: List.replicate 519 255)
  rw [HasKeyShape]
  decide +kernel

/-- All four callers reject a matching 33-byte key with an
uncompressed tag. -/
theorem short_uncompressed :
    let key : List UInt8 := 4 :: List.replicate 32 0
    MalformedReturns (1 :: 0 :: 33 :: key) ⟨1, [0]⟩ ⟨33, key⟩ := by
  let key : List UInt8 := 4 :: List.replicate 32 0
  apply rejected
  · refine PushSequence.cons (op := 1) (suffix := 0 :: 33 :: key)
      (token := ⟨1, [0]⟩) (rest := 33 :: key) (by decide +kernel) (by decide) (by decide) ?_
    exact PushSequence.cons (op := 33) (suffix := key) (token := ⟨33, key⟩) (rest := [])
      (by decide +kernel) (by simp [key]) (by simp [key]) .nil
  · change ¬ HasKeyShape (4 :: List.replicate 32 0)
    rw [HasKeyShape]
    decide +kernel

/-- All four callers reject a matching 65-byte key with a
compressed tag. -/
theorem long_compressed :
    let key : List UInt8 := 2 :: List.replicate 64 0
    MalformedReturns (1 :: 0 :: 65 :: key) ⟨1, [0]⟩ ⟨65, key⟩ := by
  let key : List UInt8 := 2 :: List.replicate 64 0
  apply rejected
  · refine PushSequence.cons (op := 1) (suffix := 0 :: 65 :: key)
      (token := ⟨1, [0]⟩) (rest := 65 :: key) (by decide +kernel) (by decide) (by decide) ?_
    exact PushSequence.cons (op := 65) (suffix := key) (token := ⟨65, key⟩) (rest := [])
      (by decide +kernel) (by simp [key]) (by simp [key]) .nil
  · change ¬ HasKeyShape (2 :: List.replicate 64 0)
    rw [HasKeyShape]
    decide +kernel

end BtcLean.Impl.ISA.Spend.KeyHashBoundary
