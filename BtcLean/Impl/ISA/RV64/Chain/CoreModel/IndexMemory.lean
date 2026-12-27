import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockMemory
import BtcLean.Impl.ISA.RV64.Chain.HeaderIndexAt
import BtcLean.Impl.ISA.RV64.Chain.IndexGrown

/-!
  # The index with the first block in the memory of the model

  The memory has the code and the constants of Core, a new header, the parameters of a network
  and a `ChainstateManager`. The hash table of the manager has one node, and it holds the
  entry of the first block of the network. The program does not write the fixed fields of this
  entry any more.

  Checked claims:
  * `indexMemory_fit`: this memory exists for all parameters and each header.
  * `indexMemory_below`: its ranges lie below the stack.

  The claims on the objects hold in each memory with these ranges, so the model of x86-64
  uses them too.
  * `index_header`, `index_manager`, `index_first`, `index_state`, `index_code`: the objects
    are in memory.
  * `index_at`: the index is in memory, and it has the first block alone.
  * `index_clean`: the first block has not failed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open CoreSpend (Data)
open Wide

/-- The address of the new header. -/
abbrev headerAt : Nat := 0x2000000

/-- The address of the `ChainstateManager`. Its first 2048 bytes are read-only. -/
abbrev managerAt : Nat := 0x7ffff800

/-- The address of the node with the entry of the first block. -/
abbrev nodeAt : Nat := 0x90000000

/-- The place for the entry of an accepted header. -/
abbrev placeAt : Word := 0x110000000#64

/-- The rights of the program. It does not write the fixed fields of the entry any more. -/
abbrev indexAccess : Permissions := access.sealed (entrySeal (BitVec.ofNat 64 nodeAt))

/-- The bytes of the parameters. The fields without a role in these checks are zero. -/
def chainBytes (P : HeaderChainParams) : List (BitVec 8) :=
  raw P.genesis.hash.bytes ++ (List.replicate 56 0 ++ (le 4 P.version.bip34Height ++
    (List.replicate 32 0 ++ (le 4 P.version.bip65Height ++ (le 4 P.version.bip66Height ++
      (List.replicate 84 0 ++ powBytes P.pow))))))

/-- The fields of the manager that the program does not write: the address of the parameters
and the option for checkpoints. -/
def managerBytes : List (BitVec 8) :=
  le 8 paramsAt ++ (List.replicate 48 0 ++ (le 1 0 ++ List.replicate 159 0))

/-- A set without elements at the address `a`. -/
def setBytes (a : Nat) : List (BitVec 8) :=
  le 4 0 ++ (le 4 0 ++ (le 8 0 ++ (le 8 a ++ (le 8 a ++ le 8 0))))

/-- The hash table with one bucket and one node. -/
def tableBytes : List (BitVec 8) :=
  le 8 (managerAt + 2576) ++ (le 8 1 ++ (le 8 nodeAt ++ (le 8 1 ++ (le 4 1065353216 ++
    (le 4 0 ++ (le 8 0 ++ le 8 (managerAt + 2544)))))))

/-- An entry for the header `x` at height zero. The hash is at `h`. -/
def entryBytes (h : Nat) (x : BlockHeader) : List (BitVec 8) :=
  le 8 h ++ (le 8 0 ++ (le 8 0 ++ (le 4 0 ++ (List.replicate 12 0 ++
    (le 32 (Pow.coreChainWork [x]) ++ (List.replicate 16 0 ++ (le 4 0 ++
      (le 4 x.version.toNat ++ (raw x.merkleRoot.bytes ++ (le 4 x.time.toNat ++
        (le 4 x.bits.toNat ++ (le 4 x.nonce.toNat ++ List.replicate 12 0))))))))))))

/-- The node with this entry. -/
def nodeBytes (x : BlockHeader) : List (BitVec 8) :=
  le 8 0 ++ (raw x.hash.bytes ++ (entryBytes (nodeAt + 8) x ++ le 8 (hashCode x.hash).toNat))

/-- The ranges of the memory. -/
def indexMemory (P : HeaderChainParams) (x : BlockHeader) : List (Word × Array (BitVec 8)) :=
  [(BitVec.ofNat 64 headerAt, (headerBytes x).toArray),
    (BitVec.ofNat 64 paramsAt, (chainBytes P).toArray),
    (BitVec.ofNat 64 (managerAt + 1832), managerBytes.toArray),
    (BitVec.ofNat 64 (managerAt + 2176), (setBytes (managerAt + 2176)).toArray),
    (BitVec.ofNat 64 (managerAt + 2528), tableBytes.toArray),
    (BitVec.ofNat 64 (managerAt + 3272),
      (setBytes (managerAt + 3272) ++ le 8 (nodeAt + 40)).toArray),
    (BitVec.ofNat 64 nodeAt, (nodeBytes P.genesis).toArray),
    (stateAt, Pinned.words [0#64, stateAt + 24#64, 0#64, 0#64, 0#64, stateAt + 56#64, 0#64,
      0#64, 0#64])]

/-- The index with the first block. -/
def firstIndex (P : HeaderChainParams) : HeaderIndex where
  array := BitVec.ofNat 64 (managerAt + 2576)
  buckets := 1
  nodes := [BitVec.ofNat 64 nodeAt]
  head _ := P.genesis
  below _ := []
  best := BitVec.ofNat 64 (nodeAt + 40)
  changed := .leaf
  changedKey := id
  failed := .leaf
  failedKey := id

variable {P : HeaderChainParams} {x : BlockHeader} {m : Memory} {a n : Nat}
  {l : List (BitVec 8)} {extra : List (Word × Array (BitVec 8))}

private theorem chain_length : (chainBytes P).length = 272 := by
  simp only [chainBytes, List.length_append, List.length_replicate, le_length, raw_hash,
    powBytes_length]

private theorem entry_length : (entryBytes n x).length = 152 := by
  simp only [entryBytes, List.length_append, List.length_replicate, le_length, raw_hash]

private theorem node_length : (nodeBytes x).length = 200 := by
  simp only [nodeBytes, List.length_append, le_length, raw_hash, entry_length]

private theorem manager_length : managerBytes.length = 216 := by
  simp only [managerBytes, List.length_append, List.length_replicate, le_length]

private theorem set_length : (setBytes a).length = 40 := by
  simp only [setBytes, List.length_append, le_length]

private theorem table_length : tableBytes.length = 56 := by
  simp only [tableBytes, List.length_append, le_length]

/-- The ranges do not overlap. -/
theorem indexMemory_fit : Fits (indexMemory P x) := by
  constructor
  · simp only [Pinned.Separate, Pinned.sizes, indexMemory, List.map_cons, List.map_nil,
      List.size_toArray, chain_length, node_length, manager_length, set_length, table_length,
      headerBytes_length, List.length_append, le_length, Pinned.words_size, List.length_cons,
      List.length_nil]
    decide
  · simp only [indexMemory, List.forall_mem_cons, List.size_toArray, chain_length, node_length,
      manager_length, set_length, table_length, headerBytes_length, List.length_append, le_length,
      Pinned.words_size, List.length_cons, List.length_nil, List.not_mem_nil, false_implies,
      implies_true, and_true]
    decide

/-- All ranges lie below the stack. -/
theorem indexMemory_below : ∀ t ∈ indexMemory P x, t.1.toNat + t.2.size ≤ stackAt.toNat := by
  simp only [indexMemory, List.forall_mem_cons, List.size_toArray, chain_length, node_length,
    manager_length, set_length, table_length, headerBytes_length, List.length_append, le_length,
    Pinned.words_size, List.length_cons, List.length_nil, List.not_mem_nil, false_implies,
    implies_true, and_true]
  decide

/-- A range of the memory has its bytes. -/
theorem Placed.written (placed : Placed extra m) (mem : (BitVec.ofNat 64 a, l.toArray) ∈ extra)
    (some : 0 < a) (fits : a + l.length ≤ 2 ^ 47) : Written m a l := by
  refine ⟨some, fits, fun j lt => ?_⟩
  have := placed _ mem j (by simpa using lt)
  rw [BitVec.ofNat_add, this]
  simp [lt]

/-- Two ranges do not overlap. -/
def clear (r s : Word × Nat) : Bool :=
  decide (r.1.toNat + r.2 ≤ 2 ^ 63 ∧ s.1.toNat + s.2 ≤ 2 ^ 63 ∧
    (r.1.toNat + r.2 ≤ s.1.toNat ∨ s.1.toNat + s.2 ≤ r.1.toNat))

/-- The two ranges are apart. -/
theorem clear_apart {r s : Word × Nat} (h : clear r s = true) : Apart r s := by
  obtain ⟨first, second, gap⟩ := of_decide_eq_true h
  intro y one two
  have one : (y - r.1).toNat < r.2 := one
  have two : (y - s.1).toNat < s.2 := two
  bv_omega

private theorem all_clear {A B : List (Word × Nat)}
    (h : (A.all fun r => B.all fun s => clear r s) = true) : ∀ r ∈ A, ∀ s ∈ B, Apart r s :=
  fun r mem s inside => clear_apart (List.all_eq_true.mp (List.all_eq_true.mp h r mem) s inside)

/-- The manager. -/
abbrev managerWord : Word := BitVec.ofNat 64 managerAt

/-- The node. -/
abbrev nodeWord : Word := BitVec.ofNat 64 nodeAt

/-- The program may write a range above the constants without a sealed byte. -/
theorem index_own {a : Word} {k al : Nat} (aligned : a.toNat % al = 0) (above : high ≤ a.toNat)
    (low : a.toNat + k ≤ 2 ^ 47)
    (gap : ((entrySeal nodeWord).all fun s => clear s (a, k)) = true) :
    Owned indexAccess.readable indexAccess.writable al (a, k) :=
  (owned_high aligned above low).sealed fun s mem => clear_apart (List.all_eq_true.mp gap s mem)

/-- The new header is in memory. -/
theorem index_header (placed : Placed (indexMemory P x) m) :
    HeaderAt indexAccess (BitVec.ofNat 64 headerAt) x m :=
  have h := (placed.holds (.head _) (by decide)
    (by rw [headerBytes_length]; decide)).header (by decide)
  { h with object := h.object.sealed }

private theorem chain_holds (placed : Placed (indexMemory P x) m) :
    Holds m paramsAt (chainBytes P) :=
  placed.holds (.tail _ (.head _)) (by decide) (by rw [chain_length]; decide)

/-- The manager and the parameters are in memory. -/
theorem index_manager (placed : Placed (indexMemory P x) m)
    (limit : P.pow.powLimit < 2 ^ 256) (positive : 0 < P.pow.targetSpacing)
    (whole : P.pow.targetSpacing ≤ P.pow.targetTimespan) (short : P.pow.targetTimespan < 2 ^ 60)
    (one : P.version.bip34Height < 2 ^ 31) (two : P.version.bip65Height < 2 ^ 31)
    (three : P.version.bip66Height < 2 ^ 31) :
    ContextHeader.ManagerAt indexAccess managerWord (BitVec.ofNat 64 paramsAt) P m := by
  have head : Holds m (managerAt + 1832) managerBytes :=
    placed.holds (.tail _ (.tail _ (.head _))) (by decide)
      (by rw [manager_length]; decide)
  have h2 := (head.after le_length).after List.length_replicate
  have all := chain_holds placed
  have c1 := (all.after (raw_hash _)).after List.length_replicate
  have c2 := (c1.after le_length).after List.length_replicate
  have c3 := c2.after le_length
  have c4 := (c3.after le_length).after List.length_replicate
  have pow := c4.pow (a := paramsAt) (by decide) limit positive whole short
  refine ⟨(head.given (al := 8) (by decide) (by rw [manager_length]; decide)).sealed,
    (h2.given (al := 1) (by decide) (by simp)).sealed, head.left.number (by decide) (by decide),
    h2.left.number (by decide) (by decide), ⟨{ pow with fields := pow.fields.sealed },
      (c1.given (al := 4) (n := 44) (by decide) ?_).sealed, c1.left.number (by decide) (by omega),
      c2.left.number (by decide) (by omega), c3.left.number (by decide) (by omega),
      one, two, three⟩⟩
  simp only [List.length_append, List.length_replicate, le_length, powBytes_length]
  decide

/-- The hash of the first block is in memory. -/
theorem index_first (placed : Placed (indexMemory P x) m) :
    Given indexAccess 1 (BitVec.ofNat 64 paramsAt, 32) ∧
      Spells (BitVec.ofNat 64 paramsAt) P.genesis.hash.bytes m :=
  ⟨(chain_holds placed).given (Nat.mod_one _) (by rw [chain_length]; decide) |>.sealed,
    (chain_holds placed).left.spells⟩

/-- The state has no verdict. -/
theorem index_state (placed : Placed (indexMemory P x) m)
    {own : ∀ i < 2 ^ 46, Data indexAccess (arena + Tokenizer.word i)} {blank : Memory} :
    FreshState indexAccess (arenaHeap own blank) stateAt m := by
  have words := placed _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))
  have read (i : Nat) (lt : i < 9) := Pinned.read_words words (i := i) lt
  refine ⟨index_own (by decide) (by decide) (by decide) (by decide),
    arenaHeap_owned (by decide), ?_, read 1 (by decide), read 5 (by decide)⟩
  have none (i : Nat) (lt : i < 4) : m (stateAt + BitVec.ofNat 64 i) = 0 :=
    (words i (by rw [Pinned.words_size]; exact lt.trans (by decide))).trans
      (by interval_cases i <;> decide)
  simp only [readLE, none 0 (by decide), none 1 (by decide), none 2 (by decide),
    none 3 (by decide)]
  decide

private theorem sealed_constant {t : Word × Array (BitVec 8)} (i : Nat)
    (at_ : constants[i]? = some t) :
    Constant indexAccess t.1 t.2 (first (indexMemory P x)) :=
  have h := constant (indexMemory_fit (P := P) (x := x)) i at_
  ⟨h.given.sealed, h.bytes⟩

/-- The code and the texts are in memory. -/
theorem index_code : AcceptHeader.Code indexAccess (first (indexMemory P x)) :=
  have fit := indexMemory_fit (P := P) (x := x)
  { index := linked_sealed (indexes_linked fit)
    checks := ⟨linked_sealed (headers_linked fit), linked_sealed (uints_linked fit),
      linked_sealed (blocks_linked fit), linked_sealed (hashers_linked fit)⟩
    headerTexts := sealed_constant (t := (coreRV64HeaderTextsBase, coreRV64HeaderTexts)) 10 rfl
    contextTexts := sealed_constant
      (t := (coreRV64HeaderContextTextsBase, coreRV64HeaderContextTexts)) 11 rfl
    texts := sealed_constant (t := (coreRV64IndexTextsBase, coreRV64IndexTexts)) 12 rfl
    duplicate := ⟨(duplicate_constant fit).given.sealed, (duplicate_constant fit).bytes⟩
    empty := sealed_constant (t := (coreRV64EmptyTextBase, coreRV64EmptyText)) 13 rfl }

/-- A pointer set without elements. -/
private theorem set_at {own : ∀ i < 2 ^ 46, Data indexAccess (arena + Tokenizer.word i)}
    {blank : Memory} {key : Word → Word} (h : Written m a (setBytes a))
    (object : Owned indexAccess.readable indexAccess.writable 8 (BitVec.ofNat 64 a, 40))
    (low : a + 40 ≤ 2 ^ 46) :
    PointersAt indexAccess (arenaHeap own blank) (BitVec.ofNat 64 a) .leaf key m := by
  have at_ := h.address
  have h1 := (h.after le_length).after le_length
  have h2 := h1.after le_length
  have h3 := h2.after le_length
  have place (o : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 o = BitVec.ofNat 64 (a + o) :=
    (BitVec.ofNat_add ..).symm
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  refine ⟨⟨object, arenaHeap_owned (by omega), ⟨h.left.number (by decide) (by decide), ?_, ?_, ?_,
    rfl, 0, rfl⟩, by simp [Shape.list], by simp [Shape.list], by simp [setParts, Shape.list],
    by simp [Shape.list]⟩, by simp [Shape.list]⟩ <;> rw [place]
  · exact h1.left.number (by decide) (by decide)
  · exact h2.left.number (by decide) (by omega)
  · exact h3.left.number (by decide) (by omega)

/-- The bytes of the node. -/
private theorem node_written (placed : Placed (indexMemory P x) m) :
    Written m nodeAt (nodeBytes P.genesis) :=
  placed.written (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (by decide) (by rw [node_length]; decide)

private theorem sealed_part {k al o : Nat} {s : Word × Nat} (even : (nodeAt + o) % al = 0)
    (small : o + k ≤ 200) (mem : s ∈ entrySeal nodeWord)
    (part : ISA.Part (BitVec.ofNat 64 (nodeAt + o), k) s) :
    Given indexAccess al (BitVec.ofNat 64 (nodeAt + o), k) := by
  have at_ : nodeAt = 0x90000000 := rfl
  refine given_sealed ⟨?_, ?_, fun i lt => ⟨?_, fun zero => ?_⟩⟩ mem part
  · rw [show (BitVec.ofNat 64 (nodeAt + o)).toNat = nodeAt + o by
      rw [BitVec.toNat_ofNat]; omega]
    exact even
  · rw [BitVec.toNat_ofNat]
    dsimp only
    omega
  · dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have : (BitVec.ofNat 64 (nodeAt + o) + BitVec.ofNat 64 i).toNat = 0 :=
      congrArg BitVec.toNat zero
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    dsimp only at lt
    omega

/-- The entry of the first block. -/
theorem index_entry (placed : Placed (indexMemory P x) m) :
    EntryAt indexAccess (BitVec.ofNat 64 (nodeAt + 40)) P.genesis [] m := by
  have all := node_written placed
  have name := all.after le_length
  have e0 := (name.after (raw_hash _)).left
  have e1 := e0.after le_length
  have e2 := e1.after le_length
  have e3 := e2.after le_length
  have e4 := (e3.after le_length).after List.length_replicate
  have e5 := ((e4.after le_length).after List.length_replicate).after le_length
  have e6 := e5.after le_length
  have e7 := e6.after (raw_hash _)
  have e8 := e7.after le_length
  have e9 := e8.after le_length
  simp only [Nat.add_assoc, Nat.reduceAdd] at name e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine {
    links := sealed_part (al := 8) (by decide) (by decide) (.tail _ (.tail _ (.head _))) .refl
    total := sealed_part (al := 4) (o := 80) (by decide) (by decide)
      (.tail _ (.tail _ (.tail _ (.head _)))) .refl
    fields := sealed_part (al := 4) (o := 132) (by decide) (by decide)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) .refl
    small := by decide
    hash := ⟨BitVec.ofNat 64 (nodeAt + 8), e0.left.number (by decide) (by decide),
      ⟨sealed_part (by decide) ?_ (.head _) ?_, ?_, name.left.spells⟩⟩
    previous := e1.left.number (by decide) (by decide)
    skip := .inl (e2.left.number (by decide) (by decide))
    height := e3.left.number (by decide) (by decide)
    work := ?_
    version := e5.left.short
    root := e6.left.spells
    time := e7.left.short
    bits := e8.left.short
    nonce := e9.left.short }
  · rw [Hash256.bytes, Hash256.length_val]
    decide
  · rw [Hash256.bytes, Hash256.length_val]
    exact .refl
  · rw [Hash256.bytes, Hash256.length_val]
    decide
  · refine e4.left.long.trans (Nat.mod_eq_of_lt ?_)
    rw [Pow.coreChainWork_eq]
    exact Nat.mod_lt _ (by decide)

/-- The node of the table. -/
private theorem index_node (placed : Placed (indexMemory P x) m) :
    NodeAt indexAccess nodeWord P.genesis.hash m := by
  have all := node_written placed
  have name := all.after le_length
  have code := (name.after (raw_hash _)).after entry_length
  simp only [Nat.add_assoc, Nat.reduceAdd] at name code
  exact {
    shown := all.shown (by decide) (by rw [node_length])
    next := index_own (by decide) (by decide) (by decide) (by decide)
    given := sealed_part (al := 8) (o := 8) (by decide) (by decide) (.head _) .refl
    name := name.left.spells
    tail := sealed_part (al := 8) (o := 192) (by decide) (by decide) (.tail _ (.head _)) .refl
    code := (code.number (by decide) (hashCode _).isLt).trans (by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) }

variable {own' : ∀ i < 2 ^ 46, Data indexAccess (arena + Tokenizer.word i)} {blank : Memory}

/-- The memory of the index. -/
private theorem parts_eq : (firstIndex P).parts managerWord =
    [(managerWord + 3312#64, 8), (managerWord + 2048#64 + 480#64, 56),
      (managerWord + 2048#64 + 480#64, 48), (BitVec.ofNat 64 (managerAt + 2576), 8),
      (nodeWord, 200), (managerWord + 2048#64 + 128#64, 40), (managerWord + 3272#64, 40)] := rfl

/-- The hash table. -/
private theorem index_table (placed : Placed (indexMemory P x) m) :
    TableAt indexAccess (arenaHeap own' blank) (managerWord + 2528#64)
      (BitVec.ofNat 64 (managerAt + 2576)) 1 [nodeWord] (firstIndex P).name m := by
  have t0 : Written m (managerAt + 2528) tableBytes :=
    placed.written (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
      (by rw [table_length]; decide)
  have t1 := t0.after le_length
  have t2 := t1.after le_length
  have t3 := t2.after le_length
  have t4 := t3.after le_length
  have t6 := ((t4.after le_length).after le_length).after le_length
  have next := (node_written placed).left.number (by decide) (by decide)
  have leads : readLE m (managerWord + 2528#64 + 16#64) 8 = nodeWord :=
    t2.left.number (by decide) (by decide)
  have word : bucketWord m (BitVec.ofNat 64 (managerAt + 2576)) 0 =
      managerWord + 2528#64 + 16#64 := t6.number (by decide) (by decide)
  refine {
    object := index_own (by decide) (by decide) (by decide) (by decide)
    taken := arenaHeap_owned (by decide)
    array := index_own (by decide) (by decide) (by decide) (by decide)
    held := .inl ⟨by decide, rfl⟩
    start := t0.left.number (by decide) (by decide)
    count := t1.left.number (by decide) (by decide)
    some := by decide
    dense := by decide
    size := t3.left.number (by decide) (by decide)
    small := by decide
    factor := t4.left.number (by decide) (by decide)
    row := ⟨⟨leads, next⟩, [(0, [nodeWord])], rfl, by simp [Groups.used],
      ⟨word, by simp, fun y _ => Nat.mod_one _, trivial⟩, fun i lt out => ?_⟩
    nodes := List.forall_mem_singleton.mpr (index_node placed)
    live := List.forall_mem_singleton.mpr (arenaHeap_owned (by decide))
    apart := ?_
    distinct := List.nodup_singleton _ }
  · exact absurd (by simp [Groups.used]; omega) out
  · simp only [tableParts, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      false_implies, implies_true]
    exact ⟨⟨clear_apart (by decide), clear_apart (by decide)⟩, clear_apart (by decide)⟩

/-- The index is in memory. -/
theorem index_at (placed : Placed (indexMemory P x) m) :
    HeaderIndexAt indexAccess (arenaHeap own' blank) managerWord (firstIndex P) m := by
  have changed : Written m (managerAt + 2176) (setBytes (managerAt + 2176)) :=
    placed.written (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
      (by rw [set_length]; decide)
  have failed : Written m (managerAt + 3272)
      (setBytes (managerAt + 3272) ++ le 8 (nodeAt + 40)) :=
    placed.written (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (by decide) (by rw [List.length_append, set_length, le_length]; decide)
  refine {
    table := index_table placed
    entries := List.forall_mem_singleton.mpr ⟨index_entry placed, trivial⟩
    closed := by simp [firstIndex]
    low := by simp [firstIndex]
    status := List.forall_mem_singleton.mpr
      (index_own (by decide) (by decide) (by decide) (by decide))
    changed := set_at changed
      (index_own (by decide) (by decide) (by decide) (by decide)) (by decide)
    failed := set_at failed.left
      (index_own (by decide) (by decide) (by decide) (by decide)) (by decide)
    marked := by simp [firstIndex, Shape.list]
    slot := index_own (by decide) (by decide) (by decide) (by decide)
    slotTaken := arenaHeap_owned (by decide)
    slotValue := (failed.after set_length).number (by decide) (by decide)
    bestWork := fun _ => (index_entry placed).total
    changedGap := ?_
    failedGap := ?_
    slotGap := ?_ }
  · exact all_clear (A := [(managerWord + 2176#64, 40)]) (B := [(managerWord + 2528#64, 56),
      (managerWord + 2528#64, 48), (BitVec.ofNat 64 (managerAt + 2576), 8), (nodeWord, 200)])
      (by decide)
  · exact all_clear (A := [(managerWord + 3272#64, 40)]) (B := [
      (managerWord + 2048#64 + 480#64, 56), (managerWord + 2048#64 + 480#64, 48),
      (BitVec.ofNat 64 (managerAt + 2576), 8), (nodeWord, 200),
      (managerWord + 2048#64 + 128#64, 40)]) (by decide)
  · exact fun q mem => all_clear (A := [(managerWord + 3312#64, 8)]) (B := [
      (managerWord + 2048#64 + 480#64, 56), (managerWord + 2048#64 + 480#64, 48),
      (BitVec.ofNat 64 (managerAt + 2576), 8), (nodeWord, 200),
      (managerWord + 2048#64 + 128#64, 40), (managerWord + 3272#64, 40)]) (by decide) _
      (.head _) q mem

/-- The block of the entry has not failed. -/
theorem index_clean (placed : Placed (indexMemory P x) m) :
    readLE m (nodeWord + 128#64) 4 &&& 96#64 = 0#64 := by
  have name := (node_written placed).after le_length
  have e0 := (name.after (raw_hash _)).left
  have e4 := (((((e0.after le_length).after le_length).after le_length).after le_length).after
    List.length_replicate).after le_length
  have status : readLE m (nodeWord + 128#64) 4 = 0#64 :=
    (e4.after List.length_replicate).left.number (by decide) (by decide)
  rw [status]
  rfl

/-- The index is apart from the stack and from the places of the caller. -/
theorem index_apart {l : List (Word × Nat)}
    (gap : (l.all fun s => [(managerWord + 3312#64, 8), (managerWord + 2048#64 + 480#64, 56),
      (managerWord + 2048#64 + 480#64, 48), (BitVec.ofNat 64 (managerAt + 2576), 8),
      (nodeWord, 200), (managerWord + 2048#64 + 128#64, 40),
      (managerWord + 3272#64, 40)].all fun q => clear s q) = true) :
    ∀ s ∈ l, ∀ q ∈ (firstIndex P).parts managerWord, Apart s q := by
  rw [parts_eq]
  exact all_clear gap

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
