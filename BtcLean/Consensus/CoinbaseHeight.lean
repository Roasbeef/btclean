import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Rule
import BtcLean.Script.Num
import BtcLean.Script.Interpreter.FindAndDelete
/-!
  # The coinbase height commitment (BIP34)

  From the BIP34 height, Bitcoin Core v28.0 requires a block's coinbase
  scriptSig to begin with the serialization of `CScript() << nHeight`, and
  rejects the block with `bad-cb-height` otherwise (`ContextualCheckBlock`,
  `src/validation.cpp:4242-4249`). The deployment is buried, so
  `DeploymentActiveAfter(pindexPrev, …, DEPLOYMENT_HEIGHTINCB)` is
  `nHeight >= BIP34Height` (`src/deploymentstatus.h:13-18`).

  `pushInt64` transcribes `CScript::push_int64` (`src/script/script.h:416-431`),
  which `operator<<(int64_t)` calls (`script.h:450`): `-1` and `1` through
  `16` become the single opcode `n + (OP_1 - 1)` (`OP_1NEGATE`, `OP_1` …
  `OP_16`), `0` becomes `OP_0`, and any other value is pushed as its minimal
  Script number bytes, `CScriptNum::serialize` (`script.h:348-379`, here
  `ScriptNum.encode`), through `operator<<(std::vector<unsigned char>)`
  (`script.h:466-493`, here `pushEncoding`). `coinbaseHeightPrefix` is that
  serialization at a height.

  The rule reads the first input's scriptSig of the first transaction.
  Core reaches this check only after `CheckBlock` has required that the
  first transaction is a coinbase, so that input exists there. Here a block
  without it has the empty scriptSig `Block.firstScriptSig`, and since the
  expected prefix is never empty, the rule rejects such a block from the
  BIP34 height on.

  Core's `nHeight` is an `int`, so the theorems about the prefix's shape
  assume a height below `2 ^ 31`. Below that bound the Script number has at
  most 4 bytes, so `pushEncoding` takes its direct-push branch.

  Checked claims:
  * `pushInt64Value_pushInt64`: `pushInt64Value` recovers every integer of
    magnitude below `2 ^ 31` from its push.
  * `coinbaseHeightPrefix_injective`: two heights below `2 ^ 31` with the same
    prefix are equal.
  * `eq_of_coinbaseHeightPrefix_prefix`: if a byte string begins with the
    prefixes of two heights below `2 ^ 31`, the heights are equal, so a
    coinbase scriptSig commits to at most one height.
  * `pushInt64_eq_cons`: the push of an integer of magnitude below `2 ^ 31`
    is an opcode followed by exactly as many bytes as that opcode's direct
    push length (none for `OP_0` and the small-integer opcodes).
  * `pushInt64_length_le_of_lt`, `pushInt64_length_le`: an integer of
    magnitude below `2 ^ (8 * k - 1)` pushes in at most `k + 1` bytes, so an
    integer of magnitude below `2 ^ 63` pushes in at most 9.
  * `coinbaseHeightPrefix_length_le`: a height below `2 ^ 31` has a prefix of
    at most 5 bytes; the tests show heights with exactly 5.
  * `coinbaseHeightPrefix_ne_nil`: the prefix is never empty.
  * `coinbaseHeightRule_holds_of_lt`: below the BIP34 height every block
    satisfies the rule.
  * `coinbaseHeightRule_holds_iff`: from the BIP34 height the rule holds
    exactly when the first scriptSig begins with the height's prefix.
-/

namespace BtcLean.Consensus

open BtcLean.Script

/-- `CScript() << n` for an integer `n` (`CScript::push_int64`,
`script.h:416-431`): `-1` and `1` to `16` as `OP_1NEGATE` and `OP_1` to
`OP_16`, `0` as `OP_0`, and anything else as a push of its minimal Script
number bytes. -/
def pushInt64 (n : Int) : List UInt8 :=
  if n = -1 ∨ (1 ≤ n ∧ n ≤ 16) then [UInt8.ofNat (n + 0x50).toNat]
  else if n = 0 then [0x00]
  else pushEncoding (ScriptNum.encode n)

/-- The bytes a coinbase scriptSig must begin with at `height`:
`CScript() << nHeight` (`validation.cpp:4245`). -/
def coinbaseHeightPrefix (height : Nat) : List UInt8 :=
  pushInt64 height

/-- The value a single push from `pushInt64` stands for: a lone opcode is `0`
for `OP_0` and its value less `0x50` otherwise, and a longer push is the
Script number after its length byte. It is the left inverse
`pushInt64Value_pushInt64` proves; it is not a general script parser. -/
def pushInt64Value : List UInt8 → Int
  | [] => 0
  | [op] => if op = 0 then 0 else (op.toNat : Int) - 0x50
  | _ :: data => ScriptNum.decode data

/-- The scriptSig of the first input of the first transaction of a block, or
the empty string when the block has no transaction or that transaction has
no input. -/
def _root_.BtcLean.Block.firstScriptSig (b : Block) : List UInt8 :=
  ((b.txs.val.head?.bind fun tx => tx.body.inputs.val.head?).map
    fun input => input.scriptSig.code.val).getD []

/-- The number of data bytes that follow a direct-push opcode: the opcode
itself below `0x4c`, and none for any other opcode. -/
def directPushLength (op : UInt8) : Nat :=
  if op.toNat < 0x4c then op.toNat else 0

/-- The opcode `push_int64` gives `-1` and `1` to `16` has the value `n + 0x50`. -/
private theorem toNat_smallOpcode {n : Int} (lo : -1 ≤ n) (hi : n ≤ 16) :
    (UInt8.ofNat (n + 0x50).toNat).toNat = (n + 0x50).toNat := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by simp; omega)]

/-- An integer other than `0` has a nonempty Script number encoding. -/
private theorem encode_length_pos {n : Int} (hn : n ≠ 0) : 0 < (ScriptNum.encode n).length := by
  rcases hl : ScriptNum.encode n with _ | ⟨_, _⟩
  · have := ScriptNum.decode_encode n
    rw [hl, ScriptNum.decode_nil] at this
    exact absurd this.symm hn
  · simp

/-- Outside `-1`, `0` and `1` to `16`, an integer whose Script number has
fewer than `0x4c` bytes is pushed as its length byte followed by those
bytes. -/
private theorem pushInt64_of_large {n : Int} (h₁ : ¬(n = -1 ∨ (1 ≤ n ∧ n ≤ 16)))
    (h₀ : n ≠ 0) (h : (ScriptNum.encode n).length < 0x4c) :
    pushInt64 n = UInt8.ofNat (ScriptNum.encode n).length :: ScriptNum.encode n := by
  simp only [pushInt64, h₁, h₀, ite_false, pushEncoding]
  exact ite_eq_left h

/-- The magnitude bound `2 ^ 31` gives a Script number of at most 4 bytes. -/
private theorem encode_length_le_four {n : Int} (h : |n| < 2 ^ 31) :
    (ScriptNum.encode n).length ≤ 4 :=
  ScriptNum.encode_length_le (k := 4) (by simpa using h)

/-- `pushInt64Value` recovers every integer of magnitude below `2 ^ 31` from
its push. -/
theorem pushInt64Value_pushInt64 {n : Int} (h : |n| < 2 ^ 31) :
    pushInt64Value (pushInt64 n) = n := by
  by_cases h₁ : n = -1 ∨ (1 ≤ n ∧ n ≤ 16)
  · have lo : -1 ≤ n := by omega
    have hi : n ≤ 16 := by omega
    have hx := toNat_smallOpcode lo hi
    simp only [pushInt64, h₁, ite_true, pushInt64Value]
    rw [ite_eq_right]
    · rw [hx]; omega
    · intro h0
      have := congrArg UInt8.toNat h0
      rw [hx] at this
      simp at this
      omega
  · by_cases h₀ : n = 0
    · subst h₀; decide
    · have hle := encode_length_le_four h
      rw [pushInt64_of_large h₁ h₀ (by omega)]
      have hpos := encode_length_pos h₀
      rcases he : ScriptNum.encode n with _ | ⟨b, rest⟩
      · simp [he] at hpos
      · have := ScriptNum.decode_encode n
        rw [he] at this
        simpa [pushInt64Value] using this

/-- A height below `2 ^ 31` has magnitude below `2 ^ 31` as an integer. -/
private theorem abs_natCast_lt {height : Nat} (h : height < 2 ^ 31) :
    |(height : Int)| < 2 ^ 31 := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast h

/-- Two heights below `2 ^ 31` with the same prefix are equal. -/
theorem coinbaseHeightPrefix_injective {h₁ h₂ : Nat} (hb₁ : h₁ < 2 ^ 31) (hb₂ : h₂ < 2 ^ 31)
    (h : coinbaseHeightPrefix h₁ = coinbaseHeightPrefix h₂) : h₁ = h₂ := by
  have e₁ := pushInt64Value_pushInt64 (abs_natCast_lt hb₁)
  have e₂ := pushInt64Value_pushInt64 (abs_natCast_lt hb₂)
  unfold coinbaseHeightPrefix at h
  rw [h] at e₁
  exact_mod_cast e₁.symm.trans e₂

/-- The push of an integer of magnitude below `2 ^ 31` is an opcode followed
by exactly `directPushLength` of that opcode further bytes. -/
theorem pushInt64_eq_cons {n : Int} (h : |n| < 2 ^ 31) :
    ∃ op data, pushInt64 n = op :: data ∧ data.length = directPushLength op := by
  by_cases h₁ : n = -1 ∨ (1 ≤ n ∧ n ≤ 16)
  · have lo : -1 ≤ n := by omega
    have hi : n ≤ 16 := by omega
    have hx := toNat_smallOpcode lo hi
    simp only [pushInt64, h₁, ite_true]
    refine ⟨_, [], rfl, ?_⟩
    simp only [directPushLength, hx, List.length_nil]
    rw [ite_eq_right (by omega)]
  · by_cases h₀ : n = 0
    · subst h₀; exact ⟨0x00, [], rfl, rfl⟩
    · have hle := encode_length_le_four h
      rw [pushInt64_of_large h₁ h₀ (by omega)]
      refine ⟨_, _, rfl, ?_⟩
      simp only [directPushLength, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by simp; omega), ite_eq_left (by omega)]

/-- If a byte string begins with the prefixes of two heights below `2 ^ 31`,
the two heights are equal. -/
theorem eq_of_coinbaseHeightPrefix_prefix {h₁ h₂ : Nat} {s : List UInt8}
    (hb₁ : h₁ < 2 ^ 31) (hb₂ : h₂ < 2 ^ 31)
    (p₁ : coinbaseHeightPrefix h₁ <+: s) (p₂ : coinbaseHeightPrefix h₂ <+: s) : h₁ = h₂ := by
  obtain ⟨op₁, d₁, e₁, l₁⟩ := pushInt64_eq_cons (abs_natCast_lt hb₁)
  obtain ⟨op₂, d₂, e₂, l₂⟩ := pushInt64_eq_cons (abs_natCast_lt hb₂)
  apply coinbaseHeightPrefix_injective hb₁ hb₂
  unfold coinbaseHeightPrefix at p₁ p₂ ⊢
  rw [e₁] at p₁ ⊢
  rw [e₂] at p₂ ⊢
  obtain ⟨t₁, rfl⟩ := p₁
  obtain ⟨t₂, ht⟩ := p₂
  simp only [List.cons_append, List.cons.injEq] at ht
  obtain ⟨rfl, ht⟩ := ht
  have hlen : d₂.length = d₁.length := by omega
  have := congrArg (List.take d₁.length) ht
  rw [List.take_left' rfl, List.take_left' hlen] at this
  rw [this]

/-- An integer whose magnitude is below `2 ^ (8 * k - 1)`, for `k` below
`0x4c`, pushes in at most `k + 1` bytes. -/
theorem pushInt64_length_le_of_lt {n : Int} {k : Nat} (hk : k < 0x4c)
    (h : |n| < 2 ^ (8 * k - 1)) : (pushInt64 n).length ≤ k + 1 := by
  have hle := ScriptNum.encode_length_le h
  unfold pushInt64
  split_ifs
  · simp
  · simp
  · simp only [pushEncoding]
    rw [ite_eq_left (by omega)]
    simp only [List.length_cons]
    omega

/-- An integer of magnitude below `2 ^ 63`, every `int64_t` but the least,
pushes in at most 9 bytes. -/
theorem pushInt64_length_le {n : Int} (h : |n| < 2 ^ 63) : (pushInt64 n).length ≤ 9 :=
  pushInt64_length_le_of_lt (k := 8) (by norm_num) (by simpa using h)

/-- A height below `2 ^ 31` has a prefix of at most 5 bytes. -/
theorem coinbaseHeightPrefix_length_le {height : Nat} (h : height < 2 ^ 31) :
    (coinbaseHeightPrefix height).length ≤ 5 :=
  pushInt64_length_le_of_lt (k := 4) (by norm_num) (by simpa using abs_natCast_lt h)

/-- The prefix of every height is a nonempty byte string. -/
theorem coinbaseHeightPrefix_ne_nil (height : Nat) : coinbaseHeightPrefix height ≠ [] := by
  unfold coinbaseHeightPrefix pushInt64
  split
  · simp
  · split
    · simp
    · unfold pushEncoding
      dsimp only
      split_ifs <;> simp

/-- The BIP34 coinbase height rule over a height and a block: from
`p.bip34Height` on, the first scriptSig of the block begins with the
height's prefix (`bad-cb-height`, `validation.cpp:4242-4249`). -/
def coinbaseHeightRule (p : ChainParams) : Rule (Nat × Block) :=
  Rule.ofDecidable fun input =>
    p.bip34Height ≤ input.1 → coinbaseHeightPrefix input.1 <+: input.2.firstScriptSig

/-- Below the BIP34 height, every block satisfies the coinbase height rule. -/
theorem coinbaseHeightRule_holds_of_lt (p : ChainParams) {height : Nat} (b : Block)
    (h : height < p.bip34Height) : (coinbaseHeightRule p).Holds (height, b) :=
  fun hle => absurd hle (by omega)

/-- From the BIP34 height, the coinbase height rule holds exactly when the
block's first scriptSig begins with the height's prefix. -/
theorem coinbaseHeightRule_holds_iff (p : ChainParams) {height : Nat} (b : Block)
    (h : p.bip34Height ≤ height) :
    (coinbaseHeightRule p).Holds (height, b) ↔
      coinbaseHeightPrefix height <+: b.firstScriptSig :=
  ⟨fun hr => hr h, fun hp _ => hp⟩

end BtcLean.Consensus
