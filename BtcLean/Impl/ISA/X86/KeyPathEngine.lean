import BtcLean.Impl.ISA.X86.KeyPathReturned
import BtcLean.Impl.ISA.X86.KeyPathSupplies

/-!
  # btcd's NewEngine and Execute for a key spend of Taproot on x86-64

  The caller passes the arguments of the spend to NewEngine and then calls
  Execute. The premises are the program in memory, the transaction, the two
  scripts, the witness, the cached hashes, the spent output, the contracts of
  the library, and enough stack and heap.

  Checked claims:
  * NewEngine returns an engine and a nil error, and Execute returns nil if and
    only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (versionOneScript witnessProgram_versionOne)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees taken)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext scriptCheck)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}

/-- For every spend by the key path of Taproot, NewEngine returns an engine, and Execute agrees
with the full Script check. The witness has the signature and possibly an annex. -/
theorem KeyCaller.spends
    (h : KeyCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap most key sig at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (g : KeySupplies p lib H a fee I m tx.body base F need call most)
    (rich : keyBudget H call base items ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  obtain ⟨arrival, room⟩ := h.later vm pair main alt q s ret
  have done := (fetched_done ret).1
  have given := h.given ret arrival
  have wide : ∀ x, I x → withCell r q I x := fun _ => .inl
  have same := h.carry done wide
  have top : s.regs 4 = old + 208 := by
    rw [done.top, h.top]
    bv_omega
  refine ⟨vm, pair, main, alt, q, s, ret, ?_⟩
  have ready := h.program_called (fee := F) (need := need + 248) (spare := spare)
    (extra := KeyInputs p lib H ⟨coins.map Coin.output, i, tx⟩ ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩
      (NewEngine.given [] (versionOneScript key) at_.script at_.cap r) fee.stack call most)
    (steady := fun _ _ _ _ h same => h.steady same) (witnessProgram_versionOne h.program) done
    arrival wide (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) g.deep
    (by rw [key_length h.program]; exact room)
    ⟨h.facts g.image done arrival wide _ rfl rfl rfl, g.between.steady same, g.code.steady same,
      g.spend.steady same, g.tools.steady same⟩
  have still := h.call_off (ra := ra) arrival top
  refine (execute_key_accepts (base := base) (F := F) (need := need) (sig := sig) (wit := wit)
    (prog := r 0 + 2) (room := wcap)
    (S := NewEngine.given [] (versionOneScript key) at_.script at_.cap r)
    (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩)
    (w := opening a r vm pair (withCell r q I) spare) g.runtime rfl rfl ?_ g.more g.least h.active.1
    h.active.2 ?_ selected coined left.symm right.symm witness rfl rfl ⟨rfl, rfl⟩ h.area.2 rich
    ?_ ready).mono fun t back => h.judged back.run back.verdict
  · exact g.price _ rfl rfl (fun J heap h => h.inputs.spend.body.symm) h.short.2 le_rfl le_rfl
  · simpa using h.spent
  · refine given.kept ?_ (fun x mem => ⟨mem, still x (arrival.taking.off x mem)⟩) fun off one =>
      h.spares arrival top off 8 (by omega)
    have field := arrival.engine.read.field 0 128 (by decide)
    rw [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero vm] at field
    exact ⟨field.1, fun j lt => .inr (.inr ⟨(vm, 128), .head _, hits_offset lt⟩)⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
