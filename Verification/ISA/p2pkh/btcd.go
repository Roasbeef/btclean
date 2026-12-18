//go:build p2pkh

// Command p2pkh checks the selected input on the pinned btcd source.
package main

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"fmt"
	"log"
	"os"
	"strconv"
	"strings"

	"github.com/btcsuite/btcd/txscript/v2"
	"github.com/btcsuite/btcd/wire/v2"
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func word(s string) uint32 {
	v, err := strconv.ParseUint(s, 10, 32)
	check(err)
	return uint32(v)
}

func flags(index uint32) txscript.ScriptFlags {
	var result txscript.ScriptFlags
	for bit, flag := range []txscript.ScriptFlags{
		txscript.ScriptBip16, txscript.ScriptVerifyDERSignatures,
		txscript.ScriptStrictMultiSig, txscript.ScriptVerifyCheckLockTimeVerify,
		txscript.ScriptVerifyCheckSequenceVerify, txscript.ScriptVerifyWitness,
		txscript.ScriptVerifyTaproot,
	} {
		if index&(1<<bit) != 0 {
			result |= flag
		}
	}
	return result
}

func readHex(s string) *bytes.Reader {
	b, err := hex.DecodeString(s)
	check(err)
	return bytes.NewReader(b)
}

func main() {
	log.SetFlags(0)
	in := bufio.NewScanner(os.Stdin)
	for in.Scan() {
		f := strings.Split(in.Text(), "\t")
		if len(f) != 7 {
			log.Fatal("expected seven columns")
		}
		mask := flags(word(f[1]))
		if uint32(mask) != word(f[2]) {
			log.Fatalf("%s/%s: different Go flag word", f[0], f[1])
		}

		var tx wire.MsgTx
		raw := readHex(f[5])
		check(tx.Deserialize(raw))
		if raw.Len() != 0 || len(tx.TxIn) != 3 {
			log.Fatal("invalid three-input transaction")
		}
		outs := readHex(f[6])
		prev := txscript.NewMultiPrevOutFetcher(nil)
		for _, input := range tx.TxIn {
			var out wire.TxOut
			check(wire.ReadTxOut(outs, 0, tx.Version, &out))
			prev.AddPrevOut(input.PreviousOutPoint, &out)
		}
		if outs.Len() != 0 {
			log.Fatal("unexpected bytes after ordered outputs")
		}
		credit := prev.FetchPrevOutput(tx.TxIn[2].PreviousOutPoint)
		hashes := txscript.NewTxSigHashes(&tx, prev)
		vm, err := txscript.NewEngine(credit.PkScript, &tx, 2, mask, nil, hashes, credit.Value, prev)
		stage := "constructor"
		if err == nil {
			stage = "execute"
			err = vm.Execute()
		}
		code := "OK"
		if err != nil {
			failure, ok := err.(txscript.Error)
			if !ok {
				log.Fatalf("%s/%s: %v", f[0], f[1], err)
			}
			code = failure.ErrorCode.String()
		}
		if strconv.FormatBool(err == nil) != f[4] {
			log.Fatalf("%s/%s: expected %s, got %s at %s", f[0], f[1], f[4], code, stage)
		}
		fmt.Printf("%s\t%s\t%t\t%s\t%s\n", f[0], f[1], err == nil, stage, code)
	}
	check(in.Err())
}
