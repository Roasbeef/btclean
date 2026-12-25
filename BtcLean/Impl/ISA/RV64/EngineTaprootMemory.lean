import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.RV64.EngineProgramCalled
import BtcLean.Impl.ISA.RV64.EngineTaprootCaller
import BtcLean.Impl.ISA.RV64.KeyPathAsked
import BtcLean.Impl.ISA.RV64.KeyPathCarry
import BtcLean.Impl.ISA.RV64.TreePathAsked
import BtcLean.Impl.ISA.RV64.TreePathCarry

/-!
  # A new engine for a Taproot spend on RV64

  Checked claims:
  * `TaprootCaller.memory`: the new engine has the output key, and it leads to the witness and
    to the arguments of the signature hash. This holds as long as the inputs of the loop and
    the fields of the witness program keep their values.
  * `TaprootMemory.keyed`: verifyWitnessProgram has all that it needs for the key path.
  * `TaprootMemory.treed`: it has all that it needs for the script path.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (KeyAsked passed)
open BtcLean.Impl.ISA.RV64.WitnessTree (TreeAsked constantCarry treeCarry)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext witnessProgram?)
open BtcLean.Script.Sighash (serializeScriptCode)
open BtcLean.Script.Taproot (annex? stripAnnex)

/-- The inputs of verifyWitnessProgram for a Taproot spend: the inputs of Execute, the entry of
the table and the first 128 bytes of the engine. -/
def coreInputs (r : Nat → Word) (vm q : Word) (I : Word → Prop) (x : Word) : Prop :=
  withCell r q I x ∨ Hits (vm, 128) x

/-- The memory holds the output key `key`, the witness `items` at `wit` and the arguments of the
signature hash. The engine is at `vm`. -/
structure TaprootMemory (p : Permissions) (I J : Word → Prop) (m heap : Memory) (vm wit : Word)
    (space : Nat) (items : List Item) (key : List UInt8) (flags : Script.Flags)
    (ctx : SpendContext) (most : Nat) : Prop where
  /-- The arguments of the signature hash. -/
  base : LeafBase p J heap vm ctx most
  /-- The older inputs keep their values. -/
  older : ∀ x, I x → J x ∧ heap x = m x
  /-- The items of the witness. -/
  witness : Witnessed p J heap wit items
  /-- The transaction leads to them. -/
  slice : SliceAt heap (Spend.TxRead.entry heap (vm + 8 + 8) ctx.index + 64) wit
    (word items.length) (word space)
  /-- The output key. -/
  output : ISA.SliceAt (fun x => p.readable x ∧ J x) heap (vm + 392) key
  /-- It has an address. -/
  found : readLE heap (vm + 392) 8 ≠ 0
  /-- The version of the program. -/
  version : readLE heap (vm + 384) 8 = 1
  /-- The flags. -/
  flagged : readLE heap vm 4 = Spend.flagWord flags
  /-- The version of the script and the mark of a P2SH spend are zero. -/
  plain : readLE heap (vm + 80) 2 = 0 ∧ readLE heap (vm + 82) 1 = 0
  /-- The engine is aligned. -/
  aligned : vm.toNat % 8 = 0

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room room' space i count need cost inner fee big spare e e' sum call most more depth deep : Nat}
  {m heap : Memory}
  {r : Nat → Word} {old vm pair main alt n row method out q wit script len cap : Word}
  {sig pk key control tapscript : List UInt8} {lib : Library} {inputs : List (List UInt8)}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {items : List Item}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- A serialized script is longer than the script. -/
private theorem serialized (l : List UInt8) : l.length ≤ (serializeScriptCode l).length := by
  simp [serializeScriptCode]

/-- The script of a script path spend is an item of the witness. -/
theorem script_item
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: tapscript :: inputs) :
    ∃ x ∈ items, x.bytes = tapscript := by
  have mem : tapscript ∈ stripAnnex (items.map Item.bytes).reverse := by
    rw [← List.mem_reverse, split]
    exact .tail _ (.head _)
  refine List.mem_map.mp (List.mem_reverse.mp ?_)
  unfold stripAnnex at mem
  split at mem
  · exact List.dropLast_subset _ mem
  · exact mem

namespace TaprootCaller

/-- The new engine holds the facts of a Taproot spend. -/
theorem memory
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (P : ProgramCaller p lib H V E I m r ctx i wit items space e' sum inner need deep big)
    (A : TaprootCaller p lib live I respond rest H a room' m r old at_.script (word sig.length)
      at_.cap n row method out ctx items cost inner fee need big spare e call most more)
    (inside : (r 14).toNat < n.toNat) (found : witnessProgram? pk = some (1, key))
    (ret : Built false (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2)) rest p live respond
      old vm pair main alt r m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) (withCell r q I) vm pair main alt s.mem)
    (tab : Tabled p live old r n out vm q s.mem)
    (one : ∀ x, taken vm pair (withCell r q I) x → heap x = s.mem x)
    (two : ∀ x, Hits (vm + 384, 48) x → heap x = s.mem x) :
    TaprootMemory p I (coreInputs r vm q I) m heap vm wit space items key flags ctx most := by
  have core (x : Word) (mem : coreInputs r vm q I x) : taken vm pair (withCell r q I) x :=
    mem.imp_right fun hit => .inr ⟨(vm, 128), .head _, hit⟩
  have same (x : Word) (mem : coreInputs r vm q I x) : heap x = s.mem x := one x (core x mem)
  have old_ (x : Word) (mem : I x) : coreInputs r vm q I x ∧ heap x = m x :=
    ⟨.inl (.inl mem), (same x (.inl (.inl mem))).trans (h.same ret x mem)⟩
  have base := A.base h inside ret arrival tab
  have now := base.steady (J := coreInputs r vm q I) fun x mem => ⟨mem, same x mem⟩
  have read := arrival.engine.read
  have low (off k : Nat) (fits : off + k ≤ 128) :
      readLE heap (vm + word off) k = readLE s.mem (vm + word off) k :=
    read_kept (keep := Hits (vm, 128)) (fun x hit => same x (.inr hit))
      ⟨(read.field off k (by omega)).1, fun j lt => by
        have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩
  have high (off : Nat) (fits : 384 ≤ off ∧ off + 8 ≤ 432) :
      readLE heap (vm + word off) 8 = readLE s.mem (vm + word off) 8 :=
    read_kept (keep := Hits (vm + 384, 48)) two
      ⟨(read.field off 8 (by omega)).1, fun j lt => by
        have := hits_offset (a := vm + 384) (n := 48) (i := off - 384 + j) (by omega)
        rwa [word, BitVec.add_assoc, show (384 : Word) + BitVec.ofNat 64 (off - 384 + j) =
          BitVec.ofNat 64 off + BitVec.ofNat 64 j by
            rw [← BitVec.ofNat_add, show (384 : Word) = BitVec.ofNat 64 384 from rfl,
              ← BitVec.ofNat_add]
            congr 1
            omega, ← BitVec.add_assoc] at this⟩
  have fields := ret.fields
  have lead := h.witness_slice P ret arrival fun _ => .inl
  have there := lead.steady (J := taken vm pair (withCell r q I)) fun x mem => ⟨mem, one x mem⟩
  have ptr : readLE heap (vm + 392) 8 = r 10 + 2 :=
    (high 392 (by decide)).trans (fields.program 1)
  obtain ⟨shape, -, many, -⟩ := later_shape found (by decide)
  have long : pk.length = key.length + 2 := by rw [shape]; rfl
  have fits := (h.locking.access.lookup 0 (by omega)).2.2.1.1
  have spot (j : Nat) : r 10 + 2 + word j = r 10 + word (2 + j) := by
    rw [show word (2 + j) = 2 + word j from BitVec.ofNat_add 2 j, BitVec.add_assoc]
  have width := h.locking.fits
  have limit := h.locking.limit
  exact {
    base := now
    older := old_
    witness := P.witness.kept old_
    slice := by
      rw [h.body.2, show vm + 8 + 8 = vm + 16 from BitVec.add_assoc vm 8 8]
      exact there.slice
    output := by
      have size : readLE heap (vm + 392 + 8) 8 = word key.length := by
        rw [BitVec.add_assoc]
        exact (high 400 (by decide)).trans (fields.program 2)
      have cap' : readLE heap (vm + 392 + 16) 8 = r 12 + -2 := by
        rw [BitVec.add_assoc]
        exact (high 408 (by decide)).trans (fields.program 3)
      refine ⟨size, ?_, ?_, ?_⟩
      · rw [cap', BitVec.toNat_add, show (-2 : Word).toNat = 18446744073709551614 from rfl]
        omega
      · rw [ptr]
        refine ⟨?_, fun j lt => ?_⟩
        · rw [BitVec.toNat_add]
          change ((r 10).toNat + 2) % 2 ^ 64 + _ ≤ _
          omega
        · have lt' : 2 + j < pk.length := by omega
          have := (h.locking.access.lookup (2 + j) lt').2.2.1.2 (2 + j) lt'
          rw [show r 10 + 2 + BitVec.ofNat 64 j = r 10 + BitVec.ofNat 64 (2 + j) from spot j]
          exact ⟨this, .inl (.inl (h.scripts.2.2 _ lt'))⟩
      · rw [ptr]
        refine ShaReply.reads rfl (by omega) fun j lt => ?_
        have lt' : 2 + j < pk.length := by omega
        rw [spot, (old_ _ (h.scripts.2.2 _ lt')).2, h.locking.contents _ lt']
        simp [shape, Nat.add_comm 2 j]
    found := by
      rw [ptr]
      intro nil
      have := congrArg BitVec.toNat nil
      rw [BitVec.toNat_add] at this
      change ((r 10).toNat + 2) % 2 ^ 64 = 0 at this
      omega
    version := (high 384 (by decide)).trans (fields.program 0)
    flagged := by
      have eq := low 0 4 (by decide)
      rw [show vm + word 0 = vm from BitVec.add_zero vm] at eq
      have flag := fields.flags
      rw [show vm + 0 = vm from BitVec.add_zero vm, h.mask] at flag
      exact eq.trans flag
    plain := ⟨(low 80 2 (by decide)).trans fields.zeros.1, (low 82 1 (by decide)).trans fields.mark⟩
    aligned := ret.lined.1 }

end TaprootCaller

namespace TaprootMemory

/-- verifyWitnessProgram has all that it needs for a signature. -/
theorem keyed (M : TaprootMemory p I J m heap vm wit space items key flags ctx most)
    (P : ProgramCaller p lib H V E I m r ctx i wit items space e' sum inner need deep big)
    (A : TaprootCaller p lib live I respond rest H a room' m r old script len cap n row method out
      ctx items
      cost inner fee need big spare e call most more)
    (size : key.length = 32) (active : flags.taproot = true)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig]) (enough : e + 1072 ≤ depth) :
    KeyAsked p lib H J heap vm wit depth (e + 88) e call most ctx (items.map Item.bytes).reverse key
      sig := by
  have sub : ∀ x, I x → J x := fun x mem => (M.older x mem).1
  have same : ∀ x, I x → heap x = m x := fun x mem => (M.older x mem).2
  have null : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0 := fun x mem some' zero => by
    have := (M.witness.bytes x mem).1.2 0 (List.length_pos_iff.mpr some')
    rw [zero] at this
    exact A.null this.1
  have short (l : List UInt8) (mem : l ∈ (items.map Item.bytes).reverse) :
      (serializeScriptCode l).length ≤ most := by
    obtain ⟨x, one, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    have := A.short.2 x one
    omega
  have first := M.witness.first shape
  have mem : sig ∈ (items.map Item.bytes).reverse := by
    have : sig ∈ stripAnnex (items.map Item.bytes).reverse := by rw [shape]; exact .head _
    unfold stripAnnex at this
    split at this
    · exact List.dropLast_subset _ this
    · exact this
  have hash := M.base.hash 0
  have width : readLE heap (vm + 400) 8 = word key.length := by
    have := M.output.size
    rwa [BitVec.add_assoc] at this
  exact {
    deep := ⟨A.stack.1, enough⟩
    program := P.verify.move sub same
    spends := A.spends.move sub same
    build := A.build.carry sub same (Nat.le_add_right ..)
    aligned := M.aligned
    active := by
      rw [M.flagged]
      revert active
      generalize flags = f
      cases f
      decide +revert +kernel
    unmarked := M.plain.2
    found := ⟨M.found, by rw [width, size]; rfl⟩
    version := M.version
    rows := by
      have := M.witness.table
      rwa [← List.length_map (f := Item.bytes), ← List.length_reverse] at this
    rowsAligned := M.witness.lined
    shape := key_items shape
    args := {
      keyAt := ⟨width, by
          have := M.output.room
          rwa [BitVec.add_assoc] at this, M.output.span, M.output.bytes⟩
      sigAt := ⟨first.size, first.room, first.span, first.bytes⟩
      short := ⟨by have := M.base.most; omega, (serialized sig).trans (short sig mem)⟩
      full := fun _ => M.found
      cache := M.base.cache
      tx := hash.tx
      lined := hash.lined
      index := hash.index
      body := M.base.body
      witnessAt := M.witness.last M.slice P.few null
      annex := fun a found => short a (List.mem_of_getLast?
        ((Script.Taproot.annex?_eq_some_iff _ a).mp found).2.1)
      given := fun kind _ _ => M.base.hash kind }
    table := by
      have := M.slice.1
      rwa [show ∀ x : Word, x + 0 = x from BitVec.add_zero] at this }

/-- verifyWitnessProgram has all that it needs for a tapscript. -/
theorem treed (M : TaprootMemory p I J m heap vm wit space items key flags ctx most)
    (P : ProgramCaller p lib H V E I m r ctx i wit items space e' sum inner need deep big)
    (A : TaprootCaller p lib live I respond rest H a room' m r old script len cap n row method out
      ctx items
      cost inner fee need big spare e call most more)
    (size : key.length = 32) (active : flags.taproot = true)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: tapscript :: inputs)
    (enough : e + 904 ≤ depth) :
    TreeAsked p lib H J heap (r 27) vm wit depth (e + 88) e call most more
    (items.map Item.bytes).reverse
      inputs key control tapscript := by
  have sub : ∀ x, I x → J x := fun x mem => (M.older x mem).1
  have same : ∀ x, I x → heap x = m x := fun x mem => (M.older x mem).2
  obtain ⟨x, here, eq⟩ := script_item split
  have width : readLE heap (vm + 400) 8 = word key.length := by
    have := M.output.size
    rwa [BitVec.add_assoc] at this
  have zero : vm + word 0 = vm := BitVec.add_zero vm
  exact {
    deep := ⟨A.stack.1, enough⟩
    program := P.verify.move sub same
    build := A.build.carry sub same (Nat.le_add_right ..)
    tree := treeCarry A.tree sub same
    vector := constantCarry A.vector sub same
    leaf := A.leaf.carry sub same
    steady := A.steady
    aligned := M.aligned
    policy := by
      rw [zero, M.flagged]
      generalize flags = f
      cases f
      decide +revert +kernel
    active := by
      rw [zero, M.flagged]
      revert active
      generalize flags = f
      cases f
      decide +revert +kernel
    plain := M.plain.1
    unmarked := M.plain.2
    found := ⟨M.found, by
      change readLE heap (vm + 400) 8 = 32
      rw [width, size]
      rfl⟩
    version := M.version
    output := M.output
    size := size
    rows := by
      have := M.witness.table
      rwa [← List.length_map (f := Item.bytes), ← List.length_reverse] at this
    rowsAligned := M.witness.lined
    items := fun j lt => (M.witness.item (List.getElem?_eq_getElem lt)).1
    sizes := fun j lt => (M.witness.item (List.getElem?_eq_getElem lt)).2
    split := split
    small := by rw [← eq]; exact A.small.1 x here
    short := ⟨by have := M.base.most; omega, by rw [← eq]; exact A.short.2 x here⟩ }

end TaprootMemory

end BtcLean.Impl.ISA.RV64.NewEngine
