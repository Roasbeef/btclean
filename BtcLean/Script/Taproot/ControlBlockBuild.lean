import BtcLean.Script.Taproot.ScriptPath
/-!
  # Building a BIP341 control block

  The spender's side of the script-path commitment check. To spend a leaf
  of a Taproot tree, the spender reveals the leaf script and a control block
  (BIP341, "Constructing and spending Taproot outputs"):

  * the first byte is the leaf version with the output key's parity in its
    low bit;
  * the next 32 bytes are the x-only internal key;
  * the rest is the merkle path from the leaf towards the root, 32 bytes per
    element.

  `ControlBlock.build` lays those bytes out. The theorems below show that
  `ControlBlock.parse` reads the fields back, and that the commitment check
  `verifyScriptPath` accepts the built block against the output key that
  `tweakPubKey` computes for the internal key and the merkle root of the
  leaf and path. This is the completeness direction of the check: an honest
  spender is never refused.

  Checked claims:

  * `build_length`: a built control block is `33 + 32m` bytes for a path of
    `m` elements of 32 bytes each.
  * `parse_build`: for a leaf version with a clear low bit, a 32-byte
    internal key and a path of at most 128 elements of 32 bytes each, the
    built block parses back to exactly those fields and that parity.
  * `verifyScriptPath_build`: under the same conditions, when tweaking the
    internal key towards the root computed from the leaf script and the path
    gives the output key `q` with parity `odd`, the block built with `odd`
    makes the commitment check accept the script against `q`.
-/

namespace BtcLean.Script.Taproot

namespace ControlBlock

/-- The bytes of a BIP341 control block: the leaf version with the output
key's parity as its low bit, then the 32-byte x-only internal key, then the
merkle path elements in order from the leaf towards the root. -/
def build (leafVersion : UInt8) (outputKeyOddY : Bool) (internalKey : List UInt8)
    (path : List (List UInt8)) : List UInt8 :=
  (leafVersion ||| if outputKeyOddY then 1 else 0) :: (internalKey ++ path.flatten)

/-- The table behind `firstByte_fields`, over every byte value. -/
private theorem firstByte_fields_table :
    ∀ n < 256, (UInt8.ofNat n) &&& 1 = 0 → ∀ odd : Bool,
      (UInt8.ofNat n ||| if odd then 1 else 0) &&& 0xfe = UInt8.ofNat n ∧
        ((UInt8.ofNat n ||| if odd then 1 else 0) &&& 1 == 1) = odd := by
  decide +kernel

/-- A leaf version byte with a clear low bit keeps its value under the
parity mask `0xfe` after the parity bit is set, and the parity bit reads back
as the parity. -/
private theorem firstByte_fields {v : UInt8} (h : v &&& 1 = 0) (odd : Bool) :
    (v ||| if odd then 1 else 0) &&& 0xfe = v ∧
      ((v ||| if odd then 1 else 0) &&& 1 == 1) = odd := by
  have := firstByte_fields_table v.toNat v.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  exact this h odd

/-- The flattening of a list of 32-byte strings is 32 bytes per element. -/
private theorem flatten_length {path : List (List UInt8)}
    (hpath : ∀ e ∈ path, e.length = 32) : path.flatten.length = 32 * path.length := by
  induction path with
  | nil => rfl
  | cons e path ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hpath e List.mem_cons_self, ih fun e he => hpath e (List.mem_cons_of_mem _ he)]
    ring

/-- Cutting the flattening of a list of 32-byte strings into consecutive
32-byte pieces gives the list back. -/
private theorem range_map_flatten {path : List (List UInt8)}
    (hpath : ∀ e ∈ path, e.length = 32) :
    (List.range path.length).map (fun j => (path.flatten.drop (32 * j)).take 32) = path := by
  induction path with
  | nil => rfl
  | cons e path ih =>
    have he : e.length = 32 := hpath e List.mem_cons_self
    have ih := ih fun e he => hpath e (List.mem_cons_of_mem _ he)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [List.take_append_of_le_length (le_of_eq he.symm), List.take_of_length_le
        (le_of_eq he)]
    · conv_rhs => rw [← ih]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, List.flatten_cons, Nat.mul_succ]
      rw [show 32 * j + 32 = e.length + 32 * j by omega, ← List.drop_drop,
        List.drop_left]

/-- A control block built from a path of `m` elements of 32 bytes each and a
32-byte internal key is `33 + 32m` bytes long. -/
theorem build_length (leafVersion : UInt8) (outputKeyOddY : Bool) {internalKey : List UInt8}
    {path : List (List UInt8)} (hkey : internalKey.length = 32)
    (hpath : ∀ e ∈ path, e.length = 32) :
    (build leafVersion outputKeyOddY internalKey path).length = 33 + 32 * path.length := by
  simp only [build, List.length_cons, List.length_append, hkey, flatten_length hpath]
  omega

/-- For a leaf version whose low bit is clear, a 32-byte internal key and a
merkle path of at most 128 elements of 32 bytes each, the built control
block parses to exactly that leaf version, parity, internal key and path. -/
theorem parse_build {leafVersion : UInt8} (outputKeyOddY : Bool) {internalKey : List UInt8}
    {path : List (List UInt8)} (hversion : leafVersion &&& 1 = 0)
    (hkey : internalKey.length = 32) (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ maxPathLength) :
    parse (build leafVersion outputKeyOddY internalKey path) =
      some ⟨leafVersion, outputKeyOddY, internalKey, path⟩ := by
  have hlen := build_length leafVersion outputKeyOddY hkey hpath
  have hvalid : ValidLength (build leafVersion outputKeyOddY internalKey path).length :=
    (validLength_iff _).mpr ⟨path.length, hdepth, hlen⟩
  have hcount : ((build leafVersion outputKeyOddY internalKey path).length - 33) / 32 =
      path.length := by
    rw [hlen]; omega
  obtain ⟨hv, ho⟩ := firstByte_fields hversion outputKeyOddY
  unfold parse
  rw [ite_eq_left hvalid, hcount]
  simp only [build, hv, ho, List.take_left' hkey, List.drop_left' hkey,
    range_map_flatten hpath]

/-- For a leaf version whose low bit is clear and a merkle path of at most
128 elements of 32 bytes each: if tweaking the internal key towards the root
computed from the leaf script's `TapLeaf` hash and the path gives the output
key `q` with parity `odd`, then the control block built with `odd`, the
internal key and the path makes the script-path commitment check accept the
script against `q`. -/
theorem verifyScriptPath_build {leafVersion : UInt8} {odd : Bool}
    {internalKey script q : List UInt8} {path : List (List UInt8)}
    (hversion : leafVersion &&& 1 = 0) (hpath : ∀ e ∈ path, e.length = 32)
    (hdepth : path.length ≤ maxPathLength)
    (htweak : tweakPubKey internalKey
      (merkleRootOfPath (tapLeafHash leafVersion script) path) = some (odd, q)) :
    verifyScriptPath q (build leafVersion odd internalKey path) script = true := by
  have hkey : internalKey.length = 32 := by
    by_contra h
    rw [tweakPubKey_eq_none_of_length_ne _ h] at htweak
    cases htweak
  rw [verifyScriptPath_eq_true_iff]
  exact ⟨tweakPubKey_outputKey_length htweak, _, parse_build odd hversion hkey hpath hdepth,
    htweak⟩

end ControlBlock

end BtcLean.Script.Taproot
